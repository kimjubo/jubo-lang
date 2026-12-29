//! Reference interpreter. Slow and simple on purpose: it defines what a program means,
//! and native code is tested against it.
use crate::ast::{BinOp, Mode, UnOp};
use crate::hir::*;
use crate::{ast, host};
use std::rc::Rc;

#[derive(Debug, Clone)]
pub enum V {
    U,
    B(bool),
    I(i128),
    F(f64),
    S(Rc<Vec<u8>>),
    A(Rc<Vec<V>>),
    /// Struct fields, or an enum's variant number with its payload.
    D(u32, Rc<Vec<V>>),
}

pub struct Trap { pub msg: String, pub line: u32 }
type R<T> = Result<T, Trap>;
fn trap<T>(line: u32, m: impl Into<String>) -> R<T> { Err(Trap { msg: m.into(), line }) }

/// Prelude functions that need more than a web page has.
const OUTSIDE: [&str; 7] = ["list_dir", "exists", "try_read", "env", "now", "run", "open_url"];
fn no_web<T>(name: &str, line: u32) -> R<T> { trap(line, format!("웹 실습판에서는 쓸 수 없음: {name}. 컴퓨터에 설치한 Jubo에서만 됨")) }

enum Go { Next, Break, Continue, Return(V) }

pub struct Interp<'a> {
    p: &'a Program,
    pub out: Vec<u8>,
    sink: &'a mut dyn FnMut(&[u8]),
    args: Vec<String>,
    input: Option<Vec<u8>>,
    depth: usize,
    max_depth: usize,
    /// Steps left; None is unlimited.
    pub fuel: Option<u64>,
    /// In a web page: no files, environment or other programs.
    pub web: bool,
    clock: fn() -> f64,
}
type Fr = Vec<V>;

pub fn fmt_f64(x: f64) -> String {
    if x.is_nan() { return "nan".into(); }
    if x.is_infinite() { return if x > 0.0 { "inf".into() } else { "-inf".into() }; }
    if x == 0.0 { return if x.is_sign_negative() { "-0.0".into() } else { "0.0".into() }; }
    let mut s = String::new();
    for p in 0..17 {
        s = format!("{:.*e}", p, x);
        if s.parse::<f64>() == Ok(x) { break; }
    }
    let (m, e) = s.split_once('e').unwrap_or((&s, "0"));
    let e: i32 = e.parse().unwrap_or(0);
    let neg = m.starts_with('-');
    let mut d: String = m.chars().filter(|c| c.is_ascii_digit()).collect();
    while d.len() > 1 && d.ends_with('0') { d.pop(); }
    let body = if (0..16).contains(&e) {
        let k = e as usize + 1;
        while d.len() < k { d.push('0'); }
        let f = &d[k..];
        format!("{}.{}", &d[..k], if f.is_empty() { "0" } else { f })
    } else if (-5..0).contains(&e) {
        format!("0.{}{}", "0".repeat((-e - 1) as usize), d)
    } else {
        let f = &d[1..];
        format!("{}.{}e{}", &d[..1], if f.is_empty() { "0" } else { f }, e)
    };
    if neg { format!("-{body}") } else { body }
}

fn wrap(v: i128, bits: u8, signed: bool) -> i128 {
    let m = v & ((1i128 << bits) - 1);
    if signed && m >> (bits - 1) & 1 == 1 { m - (1i128 << bits) } else { m }
}

fn cmp<T: PartialOrd>(op: BinOp, a: &T, b: &T) -> bool {
    match op { BinOp::Eq => a == b, BinOp::Ne => a != b, BinOp::Lt => a < b, BinOp::Le => a <= b, BinOp::Gt => a > b, _ => a >= b }
}

pub fn lossy(b: &[u8]) -> String { String::from_utf8_lossy(b).to_string() }

pub fn parse_int(b: &[u8]) -> Option<i64> {
    let s = std::str::from_utf8(b).ok()?.trim_matches(|c| c == ' ' || c == '\t' || c == '\r' || c == '\n');
    let d = s.strip_prefix('-').unwrap_or(s);
    if d.is_empty() || !d.bytes().all(|c| c.is_ascii_digit()) { return None; }
    s.parse().ok()
}
pub fn parse_float(b: &[u8]) -> Option<f64> {
    let s = std::str::from_utf8(b).ok()?.trim_matches(|c| c == ' ' || c == '\t' || c == '\r' || c == '\n');
    let mut dig = false;
    for (i, c) in s.bytes().enumerate() {
        match c { b'0'..=b'9' => dig = true, b'.' => {}, b'-' | b'+' if i == 0 || matches!(s.as_bytes()[i - 1], b'e' | b'E') => {}, b'e' | b'E' if dig => {}, _ => return None }
    }
    if !dig { return None; }
    s.parse().ok()
}

impl<'a> Interp<'a> {
    pub fn new(p: &'a Program, sink: &'a mut dyn FnMut(&[u8]), args: Vec<String>, input: Option<Vec<u8>>, max_depth: usize, clock: fn() -> f64) -> Self {
        Interp { p, out: vec![], sink, args, input, depth: 0, max_depth, fuel: None, web: false, clock }
    }
    pub fn run(&mut self, f: usize) -> R<()> {
        let r = self.call(f, vec![]).map(|_| ());
        (self.sink)(&self.out);
        self.out.clear();
        r
    }
    fn call(&mut self, f: usize, args: Vec<V>) -> R<Fr> {
        let p = self.p;
        let fd = &p.fns[f];
        self.depth += 1;
        if self.depth > self.max_depth { return trap(fd.line, "함수 호출이 너무 깊음 (스택 넘침)"); }
        let mut fr: Fr = vec![V::U; fd.locals.len() + 1];
        for ((l, _, _), a) in fd.params.iter().zip(args) { fr[*l] = a; }
        let g = self.block(&fd.body, &mut fr)?;
        self.depth -= 1;
        // The last slot carries the result.
        if let (Go::Return(v), Some(s)) = (g, fr.last_mut()) { *s = v; }
        Ok(fr)
    }
    fn block(&mut self, b: &[S], fr: &mut Fr) -> R<Go> {
        for s in b {
            match self.stmt(s, fr)? { Go::Next => {} g => return Ok(g) }
        }
        Ok(Go::Next)
    }
    fn burn(&mut self) -> R<()> {
        if let Some(f) = &mut self.fuel { if *f == 0 { return trap(0, "계산이 너무 김"); } *f -= 1; }
        Ok(())
    }
    fn truth(&mut self, e: &Expr, fr: &mut Fr) -> R<bool> { Ok(matches!(self.expr(e, fr)?, V::B(true))) }
    fn int(&mut self, e: &Expr, fr: &mut Fr) -> R<i128> { if let V::I(v) = self.expr(e, fr)? { Ok(v) } else { trap(e.line, "내부 오류: 정수") } }
    fn stmt(&mut self, s: &S, fr: &mut Fr) -> R<Go> {
        self.burn()?;
        match s {
            S::Let(l, e) => { let v = self.expr(e, fr)?; fr[*l] = v; }
            S::Assign(p, op, e, line) => {
                let v = self.expr(e, fr)?;
                let st = self.steps(p, fr)?;
                let v = match op {
                    None => v,
                    Some(o) => { let old = get(&fr[p.base], &st); self.arith(*o, p.ty, old, v, *line)? }
                };
                set(&mut fr[p.base], &st, v);
            }
            S::Expr(e) => { self.expr(e, fr)?; }
            S::If(c, a, b) => { let t = self.truth(c, fr)?; return self.block(if t { a } else { b }, fr); }
            S::While(c, b) => while self.truth(c, fr)? {
                self.burn()?;
                match self.block(b, fr)? { Go::Break => break, Go::Return(v) => return Ok(Go::Return(v)), _ => {} }
            },
            S::For { var, lo, hi, body, .. } => {
                let mut i = self.int(lo, fr)?;
                let h = self.int(hi, fr)?;
                while i < h {
                    self.burn()?;
                    fr[*var] = V::I(i);
                    match self.block(body, fr)? { Go::Break => break, Go::Return(v) => return Ok(Go::Return(v)), _ => {} }
                    i += 1;
                }
            }
            S::ForIn { idx, var, seq, second, body } => {
                let st = self.steps(seq, fr)?;
                let v = get(&fr[seq.base], &st);
                let n = vlen(&v);
                let other = match second { Some((l, p)) => { let st = self.steps(p, fr)?; Some((*l, get(&fr[p.base], &st))) } None => None };
                for i in 0..n {
                    self.burn()?;
                    fr[*var] = at(&v, i);
                    if let Some(l) = idx { fr[*l] = V::I(i as i128); }
                    if let Some((l, o)) = &other { fr[*l] = at(o, i); }
                    match self.block(body, fr)? { Go::Break => break, Go::Return(v) => return Ok(Go::Return(v)), _ => {} }
                }
            }
            S::Match(p, arms) => {
                let st = self.steps(p, fr)?;
                if let V::D(tag, pay) = get(&fr[p.base], &st) {
                    for (v, binds, body) in arms {
                        if v.map_or(true, |v| v == tag as usize) {
                            for (b, x) in binds.iter().zip(pay.iter()) { fr[*b] = x.clone(); }
                            return self.block(body, fr);
                        }
                    }
                }
            }
            S::Return(e) => { let v = match e { Some(e) => self.expr(e, fr)?, None => V::U }; return Ok(Go::Return(v)); }
            S::Break => return Ok(Go::Break),
            S::Continue => return Ok(Go::Continue),
            S::Block(b) => return self.block(b, fr),
        }
        Ok(Go::Next)
    }
    /// Evaluate indexes, checking each one, into plain positions.
    fn steps(&mut self, p: &Place, fr: &mut Fr) -> R<Vec<usize>> {
        let mut st = vec![];
        for x in &p.proj {
            match x {
                Proj::Field(i) => st.push(*i),
                Proj::Key(c, line) => {
                    let K::Call(f, args) = &c.k else { return trap(*line, "내부 오류: 열쇠") };
                    let Some(Arg::Read(k)) = args.first() else { return trap(*line, "내부 오류: 열쇠") };
                    let k = self.expr(k, fr)?;
                    let m = get(&fr[p.base], &st);
                    let Some(V::I(j)) = self.call(*f, vec![m, k])?.pop() else { return trap(*line, "내부 오류: 열쇠") };
                    if j < 0 { return trap(*line, "맵에 없는 열쇠"); }
                    st.extend([1, j as usize]);
                }
                Proj::Index(e, line) => {
                    let i = self.int(e, fr)?;
                    let n = vlen(&get(&fr[p.base], &st));
                    if i < 0 || i >= n as i128 { return trap(*line, format!("번호 {i}: 범위 밖 (길이 {n})")); }
                    st.push(i as usize);
                }
            }
        }
        Ok(st)
    }
    fn arith(&self, op: BinOp, t: Ty, a: V, b: V, line: u32) -> R<V> {
        use BinOp::*;
        Ok(match (a, b) {
            (V::I(a), V::I(b)) => {
                let (bits, sg) = self.p.types.int(t).unwrap_or((64, true));
                if matches!(op, Eq | Ne | Lt | Le | Gt | Ge) { return Ok(V::B(cmp(op, &a, &b))); }
                if matches!(op, Div | Rem) && b == 0 { return trap(line, "0으로 나눔"); }
                if matches!(op, Shl | Shr) && (b < 0 || b >= bits as i128) { return trap(line, format!("{b}칸은 밀 수 없음. {bits}칸 미만이어야 함")); }
                let r = match op {
                    Add => a + b, Sub => a - b, Div => a / b,
                    Mul => match a.checked_mul(b) { Some(v) => v, None => return trap(line, "숫자가 타입 범위를 넘침") },
                    Rem => { if a / b > int_range(bits, sg).1 { return trap(line, "숫자가 타입 범위를 넘침"); } a % b }
                    AddW => wrap(a + b, bits, sg), SubW => wrap(a - b, bits, sg), MulW => wrap(a.wrapping_mul(b), bits, sg),
                    And => a & b, Or => a | b, Xor => a ^ b,
                    Shl => wrap(a << b, bits, sg), Shr => a >> b,
                    _ => return trap(line, "내부 오류: 정수 연산"),
                };
                let (lo, hi) = int_range(bits, sg);
                if r < lo || r > hi { return trap(line, "숫자가 타입 범위를 넘침"); }
                V::I(r)
            }
            (V::F(a), V::F(b)) => match op {
                Add => V::F(a + b), Sub => V::F(a - b), Mul => V::F(a * b), Div => V::F(a / b),
                _ => V::B(cmp(op, &a, &b)),
            },
            (V::B(a), V::B(b)) => V::B(match op { And => a & b, Or => a | b, Xor => a ^ b, _ => cmp(op, &a, &b) }),
            (V::S(a), V::S(b)) => V::B(cmp(op, &*a, &*b)),
            _ => return trap(line, "내부 오류: 연산"),
        })
    }
    fn text(&self, v: &V, out: &mut Vec<u8>) {
        match v {
            V::B(b) => out.extend(if *b { &b"true"[..] } else { b"false" }),
            V::I(i) => out.extend(i.to_string().bytes()),
            V::F(f) => out.extend(fmt_f64(*f).bytes()),
            V::S(s) => out.extend(s.iter()),
            _ => {}
        }
    }
    fn exprs(&mut self, v: &[Expr], fr: &mut Fr) -> R<Vec<V>> {
        let mut o = Vec::with_capacity(v.len());
        for e in v { o.push(self.expr(e, fr)?); }
        Ok(o)
    }
    fn expr(&mut self, e: &Expr, fr: &mut Fr) -> R<V> {
        Ok(match &e.k {
            K::Int(v) => V::I(*v),
            K::Float(v) => V::F(*v),
            K::Bool(v) => V::B(*v),
            K::Str(s) => V::S(Rc::new(s.clone())),
            K::Read(p) => { let st = self.steps(p, fr)?; get(&fr[p.base], &st) }
            K::Move(l) => std::mem::replace(&mut fr[*l], V::U),
            K::Bin(BinOp::LAnd, a, b) => V::B(self.truth(a, fr)? && self.truth(b, fr)?),
            K::Bin(BinOp::LOr, a, b) => V::B(self.truth(a, fr)? || self.truth(b, fr)?),
            K::Bin(op, a, b) => { let x = self.expr(a, fr)?; let y = self.expr(b, fr)?; self.arith(*op, a.ty, x, y, e.line)? }
            K::Un(op, a) => match (op, self.expr(a, fr)?) {
                (UnOp::Neg, V::F(x)) => V::F(-x),
                (UnOp::Neg, x) => self.arith(BinOp::Sub, a.ty, V::I(0), x, e.line)?,
                (UnOp::Not, V::B(b)) => V::B(!b),
                (_, V::I(x)) => { let (b, s) = self.p.types.int(a.ty).unwrap_or((64, true)); V::I(wrap(!x, b, s)) }
                _ => return trap(e.line, "내부 오류: 단항"),
            },
            K::Cast(a) => {
                let v = self.expr(a, fr)?;
                match (v, self.p.types.int(e.ty)) {
                    (V::I(x), None) => V::F(x as f64),
                    (V::F(x), None) => V::F(x),
                    (V::B(b), Some(_)) => V::I(b as i128),
                    (V::I(x), Some((b, s))) => {
                        let (lo, hi) = int_range(b, s);
                        if x < lo || x > hi { return trap(e.line, format!("{x}: {}에 안 들어감", self.p.types.name(e.ty))); }
                        V::I(x)
                    }
                    (V::F(x), Some((b, s))) => {
                        let (lo, hi) = int_range(b, s);
                        let t = x.trunc();
                        if !(t >= lo as f64 && t < (hi + 1) as f64) { return trap(e.line, format!("{}: {}에 안 들어감", fmt_f64(x), self.p.types.name(e.ty))); }
                        V::I(t as i128)
                    }
                    _ => return trap(e.line, "내부 오류: 변환"),
                }
            }
            K::Struct(v) => V::D(0, Rc::new(self.exprs(v, fr)?)),
            K::Enum(i, v) => V::D(*i as u32, Rc::new(self.exprs(v, fr)?)),
            K::Arr(v) => {
                let v = self.exprs(v, fr)?;
                V::A(Rc::new(v))
            }
            K::Rep(x, n) => {
                let x = self.expr(x, fr)?;
                let n = self.int(n, fr)?;
                if n < 0 { return trap(e.line, format!("배열 길이가 {n}")); }
                if n > 1 << 32 { return trap(e.line, "메모리 부족"); }
                V::A(Rc::new(vec![x; n as usize]))
            }
            K::Call(f, args) => {
                let fd = &self.p.fns[*f];
                // Told here and not in the prelude, so that the line is the caller's.
                if self.web && ast::split_line(fd.line).0 == 1 && OUTSIDE.contains(&fd.name.as_str()) { return no_web(&fd.name, e.line); }
                let mut vals = vec![];
                let mut back = vec![];
                for (i, a) in args.iter().enumerate() {
                    match a {
                        Arg::Read(x) | Arg::Own(x) => vals.push(self.expr(x, fr)?),
                        Arg::Mut(p) => { let st = self.steps(p, fr)?; vals.push(V::U); back.push((i, p.base, st)); }
                    }
                }
                // Lend mutable values by moving them out and back in.
                for (i, b, st) in &back { vals[*i] = replace(&mut fr[*b], st, V::U); }
                let mut inner = self.call(*f, vals)?;
                let p = self.p;
                for (i, b, st) in &back {
                    let (l, m, _) = p.fns[*f].params[*i];
                    if m == Mode::Mut { set(&mut fr[*b], st, std::mem::replace(&mut inner[l], V::U)); }
                }
                inner.pop().unwrap_or(V::U)
            }
            K::Builtin(b, args) => return self.builtin(*b, args, e, fr),
        })
    }
    fn builtin(&mut self, b: B, args: &[Arg], e: &Expr, fr: &mut Fr) -> R<V> {
        let line = e.line;
        let mut pl: Option<(Local, Vec<usize>)> = None;
        let mut v = vec![];
        for a in args {
            match a {
                Arg::Read(x) | Arg::Own(x) => v.push(self.expr(x, fr)?),
                Arg::Mut(p) => { let st = self.steps(p, fr)?; pl = Some((p.base, st)); }
            }
        }
        let f1 = |v: &[V]| if let Some(V::F(x)) = v.first() { *x } else { 0.0 };
        let bytes = |v: &V| if let V::S(s) = v { s.clone() } else { Rc::new(vec![]) };
        let num = |v: Option<&V>| if let Some(V::I(x)) = v { *x } else { 0 };
        Ok(match b {
            B::Write => {
                for x in &v { let mut o = std::mem::take(&mut self.out); self.text(x, &mut o); self.out = o; }
                if self.out.len() > 1 << 16 { (self.sink)(&self.out); self.out.clear(); }
                V::U
            }
            B::Concat | B::Str => { let mut o = vec![]; for x in &v { self.text(x, &mut o); } V::S(Rc::new(o)) }
            B::Hash => V::I(match &v[0] { V::S(s) => hash_bytes(s), V::B(b) => hash_int(*b as u64), V::I(x) => hash_int(*x as u64), _ => 0 } as i128),
            B::Len => V::I(vlen(&v[0]) as i128),
            B::Push | B::Pop | B::Clear | B::Append | B::Swap | B::Truncate => {
                let Some((l, st)) = pl else { return trap(line, "내부 오류: 배열") };
                let t = locate(&mut fr[l], &st);
                let n = vlen(t);
                match b {
                    B::Push => match (t, v.pop()) {
                        (V::A(a), Some(x)) => Rc::make_mut(a).push(x),
                        (V::S(a), Some(V::I(x))) => Rc::make_mut(a).push(x as u8),
                        _ => {}
                    },
                    B::Pop => {
                        if n == 0 { return trap(line, "빈 배열에서 pop"); }
                        return Ok(match t { V::A(a) => Rc::make_mut(a).pop().unwrap_or(V::U), V::S(a) => V::I(Rc::make_mut(a).pop().unwrap_or(0) as i128), _ => V::U });
                    }
                    B::Clear | B::Truncate => {
                        let k = if b == B::Clear { 0 } else { num(v.first()) };
                        if k < 0 { return trap(line, format!("배열 길이가 {k}")); }
                        let k = k.min(n as i128) as usize;
                        match t { V::A(a) => Rc::make_mut(a).truncate(k), V::S(a) => Rc::make_mut(a).truncate(k), _ => {} }
                    }
                    B::Append => match (t, &v[0]) {
                        (V::A(a), V::A(b)) => Rc::make_mut(a).extend(b.iter().cloned()),
                        (V::S(a), V::S(b)) => Rc::make_mut(a).extend(b.iter()),
                        _ => {}
                    },
                    _ => {
                        let (i, j) = (num(v.first()), num(v.get(1)));
                        for k in [i, j] { if k < 0 || k >= n as i128 { return trap(line, format!("번호 {k}: 범위 밖 (길이 {n})")); } }
                        match t { V::A(a) => Rc::make_mut(a).swap(i as usize, j as usize), V::S(a) => Rc::make_mut(a).swap(i as usize, j as usize), _ => {} }
                    }
                }
                V::U
            }
            B::Clone => v.remove(0),
            B::Substr => {
                let s = bytes(&v[0]);
                let (a, z) = (num(v.get(1)), num(v.get(2)));
                if a < 0 || z < a || z > s.len() as i128 { return trap(line, format!("자르는 범위 {a}..{z}가 잘못됨. 길이는 {}", s.len())); }
                V::S(Rc::new(s[a as usize..z as usize].to_vec()))
            }
            B::Sum => {
                if e.ty == F64 {
                    let mut l = [0.0f64; 8];
                    if let V::A(a) = &v[0] { for (i, x) in a.iter().enumerate() { if let V::F(x) = x { l[i % 8] += x; } } }
                    V::F(((l[0] + l[4]) + (l[2] + l[6])) + ((l[1] + l[5]) + (l[3] + l[7])))
                } else {
                    let s: i128 = match &v[0] { V::A(a) => a.iter().map(|x| num(Some(x))).sum(), V::S(s) => s.iter().map(|x| *x as i128).sum(), _ => 0 };
                    let (b, sg) = self.p.types.int(e.ty).unwrap_or((64, true));
                    let (lo, hi) = int_range(b, sg);
                    if s < lo || s > hi { return trap(line, "숫자가 타입 범위를 넘침"); }
                    V::I(s)
                }
            }
            B::Sqrt => V::F(f1(&v).sqrt()),
            B::Sin => V::F(f1(&v).sin()),
            B::Cos => V::F(f1(&v).cos()),
            B::Exp => V::F(f1(&v).exp()),
            B::Ln => V::F(f1(&v).ln()),
            B::Floor => V::F(f1(&v).floor()),
            B::Ceil => V::F(f1(&v).ceil()),
            B::Pow => V::F(f1(&v).powf(f1(&v[1..]))),
            B::Abs => match v[0] {
                V::F(x) => V::F(x.abs()),
                V::I(x) if x < 0 => self.arith(BinOp::Sub, e.ty, V::I(0), V::I(x), line)?,
                _ => v.remove(0),
            },
            B::Min | B::Max => {
                let V::B(lt) = self.arith(if b == B::Min { BinOp::Lt } else { BinOp::Gt }, e.ty, v[0].clone(), v[1].clone(), line)? else { return trap(line, "내부 오류") };
                v.swap_remove(if lt { 0 } else { 1 })
            }
            B::Assert => { if !matches!(v[0], V::B(true)) { return trap(line, lossy(&bytes(&v[1]))); } V::U }
            B::Fail => return trap(line, lossy(&bytes(&v[0]))),
            B::ReadFile if self.web => return no_web("read_file", line),
            B::WriteFile if self.web => return no_web("write_file", line),
            B::ReadFile => {
                let n = lossy(&bytes(&v[0]));
                match std::fs::read(&n) { Ok(b) => V::S(Rc::new(b)), Err(_) => return trap(line, format!("파일을 읽을 수 없음: {n}")) }
            }
            B::WriteFile => {
                let n = lossy(&bytes(&v[0]));
                if std::fs::write(&n, &*bytes(&v[1])).is_err() { return trap(line, format!("파일을 쓸 수 없음: {n}")); }
                V::U
            }
            B::Args => V::A(Rc::new(self.args.iter().map(|a| V::S(Rc::new(a.clone().into_bytes()))).collect())),
            B::Clock => V::F((self.clock)()),
            B::Now => V::I(host::now() as i128),
            B::Exists => V::B(host::exists(&bytes(&v[0]))),
            B::ListDir | B::TryRead | B::Env => {
                let p = bytes(&v[0]);
                let got = match b {
                    B::ListDir => host::list_dir(&p).map(|l| V::A(Rc::new(l.into_iter().map(|n| V::S(Rc::new(n))).collect()))),
                    B::TryRead => host::try_read(&p).map(|s| V::S(Rc::new(s))),
                    _ => host::env(&p).map(|s| V::S(Rc::new(s))),
                };
                let ok = got.is_some();
                if let (Some(x), Some((l, st))) = (got, pl) { set(&mut fr[l], &st, x); }
                V::B(ok)
            }
            B::Run | B::Open => {
                (self.sink)(&self.out);
                self.out.clear();
                V::B(match (b, v.get(1)) {
                    (B::Run, Some(V::A(a))) => host::run(&bytes(&v[0]), &a.iter().map(|x| bytes(x).to_vec()).collect::<Vec<_>>(), &bytes(&v[2])),
                    _ => host::open(&bytes(&v[0])),
                })
            }
            B::Input => {
                let b = match self.input.take() { Some(b) => b, None => { let mut b = vec![]; let _ = std::io::Read::read_to_end(&mut std::io::stdin(), &mut b); b } };
                self.input = Some(vec![]);
                V::S(Rc::new(b))
            }
            B::ParseInt => match parse_int(&bytes(&v[0])) { Some(x) => V::I(x as i128), None => return trap(line, format!("숫자가 아님: {}", lossy(&bytes(&v[0])))) },
            B::ParseFloat => match parse_float(&bytes(&v[0])) { Some(x) => V::F(x), None => return trap(line, format!("숫자가 아님: {}", lossy(&bytes(&v[0])))) },
        })
    }
}

const K1: u64 = 0x9E37_79B9_7F4A_7C15;
const K2: u64 = 0xD6E8_FEB8_6659_FD93;
/// The same as in llvm.rs and runtime.c, though only speed depends on it.
fn hash_int(x: u64) -> u64 { let h = x.wrapping_mul(K1); (h ^ h >> 32).wrapping_mul(K2) }
fn hash_bytes(b: &[u8]) -> u64 {
    let mut h = (b.len() as u64).wrapping_mul(K1);
    for c in b.chunks(8) {
        let mut w = [0u8; 8];
        w[..c.len()].copy_from_slice(c);
        h = (h ^ u64::from_le_bytes(w)).wrapping_mul(K1);
        h ^= h >> 32;
    }
    h.wrapping_mul(K2)
}

fn vlen(v: &V) -> usize { match v { V::A(a) => a.len(), V::S(s) => s.len(), _ => 0 } }
fn at(v: &V, i: usize) -> V {
    match v { V::A(a) | V::D(_, a) => a.get(i).cloned().unwrap_or(V::U), V::S(s) => V::I(s.get(i).copied().unwrap_or(0) as i128), _ => V::U }
}
fn get(v: &V, st: &[usize]) -> V {
    match st {
        [] => v.clone(),
        [i, rest @ ..] => match v {
            V::A(a) | V::D(_, a) => a.get(*i).map_or(V::U, |x| get(x, rest)),
            _ => at(v, *i),
        },
    }
}
fn locate<'v>(v: &'v mut V, st: &[usize]) -> &'v mut V {
    let mut cur = v;
    for i in st {
        if !matches!(cur, V::A(_) | V::D(..)) { return cur; }
        match cur { V::A(a) | V::D(_, a) => cur = &mut Rc::make_mut(a)[*i], other => return other }
    }
    cur
}
fn replace(v: &mut V, st: &[usize], x: V) -> V {
    if let [init @ .., last] = st {
        if let V::S(s) = locate(v, init) {
            let c = &mut Rc::make_mut(s)[*last];
            let old = V::I(*c as i128);
            if let V::I(n) = x { *c = n as u8; }
            return old;
        }
    }
    std::mem::replace(locate(v, st), x)
}
fn set(v: &mut V, st: &[usize], x: V) { replace(v, st, x); }
