//! Types, moves and exclusive access. Everything the back ends trust is proven here.
use crate::ast::*;
use crate::hir::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

struct Sig { params: Vec<(Mode, Ty)>, ret: Ty }

/// Module number and position in it.
type At = (usize, usize);
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum TDef { Struct(At), Enum(At) }
enum Found { Ty(Ty), Def(TDef) }

/// Where a piece of source is read: its module, and what type parameters stand for.
#[derive(Clone)]
struct Env { module: usize, t: HashMap<String, Ty> }

const PRELUDE: usize = 1;

struct Global {
    types: Types,
    mods: Rc<Vec<Module>>,
    tdef: HashMap<(usize, String), TDef>,
    fdef: HashMap<(usize, String), At>,
    consts: HashMap<(usize, String), Ex>,
    tinst: HashMap<(TDef, Vec<Ty>), Ty>,
    finst: HashMap<(At, Vec<Ty>), usize>,
    sigs: Vec<Sig>,
    /// Functions whose bodies are still to be checked.
    queue: VecDeque<(usize, At, Vec<Ty>)>,
    depth: usize,
    fresh: Vec<(TDef, Ty)>,
    map: Option<At>,
}

/// Path used to decide whether two places can overlap. None is "any element".
type Path = (Local, Vec<Option<usize>>);

#[derive(Clone)]
struct Flow { moved: HashSet<Local>, dead: bool }

struct LoopCx { depth: usize, start: HashSet<Local>, breaks: Vec<HashSet<Local>>, has_break: bool }

struct Fx<'a> {
    g: &'a mut Global,
    env: Env,
    locals: Vec<LocalD>,
    mutable: Vec<bool>,
    can_move: Vec<bool>,
    alias: HashMap<Local, Path>,
    loop_depth: Vec<usize>,
    scopes: Vec<HashMap<String, Local>>,
    flow: Flow,
    loops: Vec<LoopCx>,
    frozen: Vec<Path>,
    par: Option<ParCx>,
    ret: Ty,
}
struct ParCx { var: Local, first_inner: Local, written: Vec<(Local, String)> }

fn overlap(a: &Path, b: &Path) -> bool {
    a.0 == b.0 && a.1.iter().zip(&b.1).all(|(x, y)| x.is_none() || y.is_none() || x == y)
}

/// Module 0 is the main file and module 1 the prelude.
pub fn check(mods: Vec<Module>, files: Vec<String>) -> Res<Program> {
    let mods = Rc::new(mods);
    let mut g = Global {
        types: Types::new(), mods: mods.clone(), tdef: HashMap::new(), fdef: HashMap::new(), consts: HashMap::new(), tinst: HashMap::new(),
        finst: HashMap::new(), sigs: vec![], queue: VecDeque::new(), depth: 0, fresh: vec![], map: None,
    };
    for (mi, m) in mods.iter().enumerate() {
        for (i, s) in m.structs.iter().enumerate() {
            g.define(mi, &s.name, TDef::Struct((mi, i)), s.line)?;
            if s.fields.is_empty() { return err(s.line, "struct에는 필드가 하나 이상 필요함"); }
            for (j, f) in s.fields.iter().enumerate() { if s.fields[..j].iter().any(|x| x.0 == f.0) { return err(s.line, format!("필드 이름이 겹침: {}", f.0)); } }
            if mi == PRELUDE && s.name == "Map" { g.map = Some((mi, i)); }
        }
        for (i, e) in m.enums.iter().enumerate() {
            g.define(mi, &e.name, TDef::Enum((mi, i)), e.line)?;
            if e.variants.is_empty() { return err(e.line, "enum에는 항목이 하나 이상 필요함"); }
            for (j, v) in e.variants.iter().enumerate() { if e.variants[..j].iter().any(|x| x.0 == v.0) { return err(e.line, format!("항목 이름이 겹침: {}", v.0)); } }
        }
        for (n, e) in &m.consts {
            if g.consts.insert((mi, n.clone()), e.clone()).is_some() { return err(e.line, format!("상수 이름이 겹침: {n}")); }
            if !matches!(e.k, Ek::Int(_) | Ek::Float(_) | Ek::Bool(_) | Ek::Str(_)) { return err(e.line, "상수에는 숫자, 문자열, true, false만 됨"); }
        }
        for (i, f) in m.fns.iter().enumerate() {
            if builtin(&f.name).is_some() { return err(f.line, format!("{}@은 이미 있는 기본 함수 이름", f.name)); }
            if g.fdef.insert((mi, f.name.clone()), (mi, i)).is_some() { return err(f.line, format!("함수 이름이 겹침: {}", f.name)); }
            if f.name == "main" && mi == 0 && !(f.params.is_empty() && f.ret.is_none() && f.tps.is_empty()) { return err(f.line, "main은 인자와 반환값이 없어야 함"); }
        }
    }
    // Declarations without type parameters are checked even if nothing uses them, except
    // the prelude's functions, which would only make every program bigger.
    for (mi, m) in mods.iter().enumerate() {
        for (i, s) in m.structs.iter().enumerate() { if s.tps.is_empty() { g.inst_type(TDef::Struct((mi, i)), vec![], s.line)?; } }
        for (i, e) in m.enums.iter().enumerate() { if e.tps.is_empty() { g.inst_type(TDef::Enum((mi, i)), vec![], e.line)?; } }
    }
    for (mi, m) in mods.iter().enumerate() {
        for (i, f) in m.fns.iter().enumerate() { if f.tps.is_empty() && mi != PRELUDE { g.inst_fn((mi, i), vec![], f.line)?; } }
    }
    let mut fns: Vec<Option<Func>> = vec![];
    let mut tests = vec![];
    for (name, body, line) in &mods[0].tests {
        let id = g.sigs.len();
        g.sigs.push(Sig { params: vec![], ret: UNIT });
        fns.resize(id + 1, None);
        fns[id] = Some(func(&mut g, Env { module: 0, t: HashMap::new() }, &format!("test.{}", tests.len()), &[], &[], UNIT, body, *line)?);
        tests.push((name.clone(), id));
    }
    while let Some((id, at, args)) = g.queue.pop_front() {
        let f = &mods[at.0].fns[at.1];
        let names: Vec<_> = f.params.iter().map(|p| (p.name.clone(), p.line)).collect();
        let (params, ret) = (g.sigs[id].params.clone(), g.sigs[id].ret);
        let env = Env { module: at.0, t: f.tps.iter().cloned().zip(args.iter().copied()).collect() };
        let r = func(&mut g, env, &f.name, &names, &params, ret, &f.body, f.line);
        let done = r.map_err(|mut e| {
            if !args.is_empty() {
                let what: Vec<_> = f.tps.iter().zip(&args).map(|(p, a)| {
                    let n = g.types.name(*a);
                    if n.chars().count() > 60 { format!("{p} = {}…", n.chars().take(60).collect::<String>()) } else { format!("{p} = {n}") }
                }).collect();
                e.msg = format!("{} [{}, {}]", e.msg, f.name, what.join(", "));
            }
            e
        })?;
        if fns.len() <= id { fns.resize(id + 1, None); }
        fns[id] = Some(done);
    }
    let main = g.fdef.get(&(0, "main".to_string())).and_then(|a| g.finst.get(&(*a, vec![]))).copied();
    let Some(fns) = fns.into_iter().collect::<Option<Vec<Func>>>() else { return err(0, "내부 오류: 함수") };
    par_calls(&fns)?;
    Ok(Program { files, types: g.types, fns, main, tests })
}

/// Functions called from a parallel loop must not print, touch files or start programs, directly or not.
fn par_calls(fns: &[Func]) -> Res<()> {
    let mut io: Vec<bool> = vec![false; fns.len()];
    for (i, f) in fns.iter().enumerate() {
        walk_exprs(&f.body, &mut |e| if matches!(e.k, K::Builtin(b, _) if b.outside()) { io[i] = true; });
    }
    loop {
        let mut changed = false;
        for (i, f) in fns.iter().enumerate() {
            if !io[i] { let mut hit = false; walk_calls(&f.body, &mut |c| hit |= io[c]); if hit { io[i] = true; changed = true; } }
        }
        if !changed { break; }
    }
    fn find(b: &[S], fns: &[Func], io: &[bool]) -> Res<()> {
        for s in b {
            match s {
                S::For { body, par, .. } => {
                    if *par {
                        let mut bad = None;
                        walk_exprs(body, &mut |e| if let K::Call(f, _) = e.k { if io[f] { bad = Some((e.line, f)); } });
                        if let Some((l, f)) = bad { return err(l, format!("par for에서는 {}@을 부를 수 없음. 안에서 출력하거나 파일, 다른 프로그램을 다룸", fns[f].name)); }
                    }
                    find(body, fns, io)?;
                }
                S::If(_, a, b) => { find(a, fns, io)?; find(b, fns, io)?; }
                S::While(_, b) | S::Block(b) | S::ForIn { body: b, .. } => find(b, fns, io)?,
                S::Match(_, arms) => for a in arms { find(&a.2, fns, io)?; },
                _ => {}
            }
        }
        Ok(())
    }
    for f in fns { find(&f.body, fns, &io)?; }
    Ok(())
}

fn reaches(t: &Types, from: Ty, to: Ty) -> bool {
    let mut seen = HashSet::new();
    let mut todo = vec![from];
    while let Some(x) = todo.pop() {
        if x == to { return true; }
        if seen.insert(x) { todo.extend(inner_types(t, x)); }
    }
    false
}
fn reaches_unboxed(t: &Types, from: Ty, to: Ty) -> bool {
    let mut seen = HashSet::new();
    let mut todo = vec![from];
    while let Some(x) = todo.pop() {
        if x == to { return true; }
        if seen.insert(x) {
            if !matches!(t.list[x], T::Enum(e) if t.enums[e].heap) { todo.extend(inner_types(t, x)); }
        }
    }
    false
}

fn inner_types(t: &Types, x: Ty) -> Vec<Ty> {
    match &t.list[x] {
        T::Struct(s) => t.structs[*s].fields.iter().map(|f| f.1).collect(),
        T::Enum(e) => t.enums[*e].variants.iter().flat_map(|v| v.1.clone()).collect(),
        _ => vec![],
    }
}

fn func(g: &mut Global, env: Env, name: &str, names: &[(String, u32)], params: &[(Mode, Ty)], ret: Ty, body: &[St], line: u32) -> Res<Func> {
    let mut fx = Fx {
        g, env, locals: vec![], mutable: vec![], can_move: vec![], alias: HashMap::new(), loop_depth: vec![],
        scopes: vec![HashMap::new()], flow: Flow { moved: HashSet::new(), dead: false }, loops: vec![], frozen: vec![], par: None, ret,
    };
    let mut ps = vec![];
    for ((n, l), (mode, ty)) in names.iter().zip(params) {
        if fx.scopes[0].contains_key(n) { return err(*l, format!("인자 이름이 겹침: {n}")); }
        let id = fx.local(n, *ty, *mode == Mode::Mut, *mode == Mode::Own);
        ps.push((id, *mode, *ty));
    }
    let body = fx.block(body)?;
    if ret != UNIT && !fx.flow.dead { return err(line, format!("{name}: 값을 돌려주지 않고 끝나는 길이 있음. return이 필요함")); }
    Ok(Func { name: name.into(), params: ps, ret, locals: fx.locals, body, line })
}

fn private(n: &str) -> bool { n.starts_with('_') }

impl Global {
    fn define(&mut self, m: usize, n: &str, d: TDef, line: u32) -> Res<()> {
        if scalar_name(n).is_some() || self.tdef.insert((m, n.into()), d).is_some() { return err(line, format!("타입 이름이 겹침: {n}")); }
        Ok(())
    }
    fn link(&self, from: usize, n: &str) -> Option<usize> { self.mods[from].links.iter().find(|l| l.0 == n).map(|l| l.1) }
    fn module(&self, from: usize, n: &str, line: u32) -> Res<usize> {
        match self.link(from, n) { Some(m) => Ok(m), None => err(line, format!("{n}@을 불러오지 않음. 파일 위쪽에 'use {n}'을 쓸 것")) }
    }
    fn find_type(&self, env: &Env, module: Option<&str>, n: &str, line: u32) -> Res<Found> {
        if let Some(m) = module {
            let mi = self.module(env.module, m, line)?;
            if private(n) { return err(line, format!("{n}@은 {m} 안에서만 쓰는 이름")); }
            return match self.tdef.get(&(mi, n.to_string())) { Some(d) => Ok(Found::Def(*d)), None => err(line, format!("{m}에 {n} 타입이 없음")) };
        }
        if let Some(t) = env.t.get(n) { return Ok(Found::Ty(*t)); }
        if let Some(t) = scalar_name(n) { return Ok(Found::Ty(t)); }
        for m in [env.module, PRELUDE] { if let Some(d) = self.tdef.get(&(m, n.to_string())) { return Ok(Found::Def(*d)); } }
        err(line, format!("모르는 타입: {n}"))
    }
    fn tparams(&self, d: TDef) -> &[String] {
        match d { TDef::Struct((m, i)) => &self.mods[m].structs[i].tps, TDef::Enum((m, i)) => &self.mods[m].enums[i].tps }
    }
    fn ty(&mut self, t: &TyE, env: &Env, line: u32) -> Res<Ty> {
        match t {
            TyE::Arr(e) => { let e = self.ty(e, env, line)?; Ok(self.types.intern(T::Arr(e))) }
            TyE::Name(m, n, args) => match self.find_type(env, m.as_deref(), n, line)? {
                Found::Ty(t) => if args.is_empty() { Ok(t) } else { err(line, format!("{n}에는 <>를 쓸 수 없음")) },
                Found::Def(d) => {
                    let want = self.tparams(d).len();
                    if want != args.len() { return err(line, format!("{n}에는 타입 인자가 {want}개 필요함. {}개를 적음", args.len())); }
                    let mut a = vec![];
                    for x in args { a.push(self.ty(x, env, line)?); }
                    self.inst_type(d, a, line)
                }
            },
        }
    }
    /// `<A, B>`, refusing types so deep that their names alone would fill the screen.
    fn arg_list(&self, args: &[Ty], line: u32, endless: &str) -> Res<String> {
        if args.is_empty() { return Ok(String::new()); }
        let s = args.iter().map(|a| self.types.name(*a)).collect::<Vec<_>>().join(", ");
        if s.len() > 500 { return err(line, endless); }
        Ok(format!("<{s}>"))
    }
    /// The type a declaration becomes for these type arguments.
    fn inst_type(&mut self, d: TDef, args: Vec<Ty>, line: u32) -> Res<Ty> {
        if let Some(t) = self.tinst.get(&(d, args.clone())) { return Ok(*t); }
        if self.depth > 64 || self.tinst.len() > 20_000 { return err(line, "타입이 끝없이 늘어남"); }
        let mods = self.mods.clone();
        let list = self.arg_list(&args, line, "타입이 끝없이 늘어남")?;
        self.depth += 1;
        let t;
        match d {
            TDef::Struct(at) => {
                let s = &mods[at.0].structs[at.1];
                if self.map == Some(at) && !(self.types.int(args[0]).is_some() || args[0] == BOOL || args[0] == STR) {
                    return err(line, format!("맵의 열쇠는 정수, bool, str만 됨. 받은 타입: {}", self.types.name(args[0])));
                }
                let id = self.types.structs.len();
                self.types.structs.push(StructD { name: format!("{}{list}", s.name), fields: vec![], origin: at, args: args.clone() });
                t = self.types.intern(T::Struct(id));
                self.tinst.insert((d, args.clone()), t);
                self.fresh.push((d, t));
                let env = Env { module: at.0, t: s.tps.iter().cloned().zip(args).collect() };
                let mut f = vec![];
                for (n, x) in &s.fields { f.push((n.clone(), self.ty(x, &env, s.line)?)); }
                self.types.structs[id].fields = f;
            }
            TDef::Enum(at) => {
                let e = &mods[at.0].enums[at.1];
                let id = self.types.enums.len();
                self.types.enums.push(EnumD { name: format!("{}{list}", e.name), variants: vec![], heap: false, origin: at, args: args.clone() });
                t = self.types.intern(T::Enum(id));
                self.tinst.insert((d, args.clone()), t);
                self.fresh.push((d, t));
                let env = Env { module: at.0, t: e.tps.iter().cloned().zip(args).collect() };
                let mut v = vec![];
                for (n, xs) in &e.variants {
                    let mut ts = vec![];
                    for x in xs { ts.push(self.ty(x, &env, e.line)?); }
                    v.push((n.clone(), ts));
                }
                self.types.enums[id].variants = v;
            }
        }
        self.depth -= 1;
        if self.depth == 0 { self.settle()?; }
        Ok(t)
    }
    /// Once a group of types is complete: an enum that holds itself lives behind a pointer,
    /// and a struct that holds itself with no enum or array between has no end.
    fn settle(&mut self) -> Res<()> {
        let fresh = std::mem::take(&mut self.fresh);
        for (_, t) in &fresh {
            if let T::Enum(i) = self.types.list[*t] {
                let heap = self.types.enums[i].variants.iter().any(|v| v.1.iter().any(|x| reaches(&self.types, *x, *t)));
                self.types.enums[i].heap = heap;
            }
        }
        for (d, t) in &fresh {
            if let (T::Struct(i), TDef::Struct(at)) = (&self.types.list[*t], d) {
                let s = &self.types.structs[*i];
                if s.fields.iter().any(|f| reaches_unboxed(&self.types, f.1, *t)) {
                    return err(self.mods[at.0].structs[at.1].line, format!("{0} 안에 {0}@이 바로 들어감. 크기가 끝이 없음. [{0}]처럼 배열로 감쌀 것", s.name));
                }
            }
        }
        Ok(())
    }
    fn inst_fn(&mut self, at: At, args: Vec<Ty>, line: u32) -> Res<usize> {
        if let Some(i) = self.finst.get(&(at, args.clone())) { return Ok(*i); }
        if self.sigs.len() > 50_000 { return err(line, "함수가 끝없이 늘어남. 부를 때마다 타입이 달라짐"); }
        self.arg_list(&args, line, "함수가 끝없이 늘어남. 부를 때마다 타입이 달라짐")?;
        let mods = self.mods.clone();
        let f = &mods[at.0].fns[at.1];
        let env = Env { module: at.0, t: f.tps.iter().cloned().zip(args.iter().copied()).collect() };
        let mut params = vec![];
        for p in &f.params { params.push((p.mode, self.ty(&p.ty, &env, p.line)?)); }
        let ret = match &f.ret { Some(t) => self.ty(t, &env, f.line)?, None => UNIT };
        let id = self.sigs.len();
        self.sigs.push(Sig { params, ret });
        self.finst.insert((at, args.clone()), id);
        self.queue.push_back((id, at, args));
        Ok(id)
    }
    /// Learn type parameters of a declaration in `module` by laying `t` over a real type.
    fn unify(&self, t: &TyE, real: Ty, module: usize, tps: &[String], got: &mut HashMap<String, Ty>) {
        match t {
            TyE::Arr(e) => if let T::Arr(r) = self.types.list[real] { self.unify(e, r, module, tps, got) },
            TyE::Name(None, n, args) if args.is_empty() && tps.contains(n) => { got.entry(n.clone()).or_insert(real); }
            TyE::Name(m, n, args) if !args.is_empty() => {
                let (origin, real_args) = match &self.types.list[real] {
                    T::Struct(i) => (TDef::Struct(self.types.structs[*i].origin), &self.types.structs[*i].args),
                    T::Enum(i) => (TDef::Enum(self.types.enums[*i].origin), &self.types.enums[*i].args),
                    _ => return,
                };
                let env = Env { module, t: HashMap::new() };
                if matches!(self.find_type(&env, m.as_deref(), n, 0), Ok(Found::Def(d)) if d == origin) {
                    for (a, r) in args.iter().zip(real_args) { self.unify(a, *r, module, tps, got); }
                }
            }
            _ => {}
        }
    }
    /// The type `t` stands for, if everything it mentions is known by now.
    fn known(&mut self, t: &TyE, module: usize, tps: &[String], got: &HashMap<String, Ty>, line: u32) -> Res<Option<Ty>> {
        fn open(t: &TyE, tps: &[String], got: &HashMap<String, Ty>) -> bool {
            match t { TyE::Arr(e) => open(e, tps, got), TyE::Name(m, n, a) => (m.is_none() && tps.contains(n) && !got.contains_key(n)) || a.iter().any(|x| open(x, tps, got)) }
        }
        if open(t, tps, got) { return Ok(None); }
        self.ty(t, &Env { module, t: got.clone() }, line).map(Some)
    }
    /// Key and value types, if `t` is a map.
    fn map_kv(&self, t: Ty) -> Option<(Ty, Ty)> {
        if let T::Struct(i) = self.types.list[t] {
            let s = &self.types.structs[i];
            if Some(s.origin) == self.map { return Some((s.args[0], s.args[1])); }
        }
        None
    }
}

fn scalar_name(n: &str) -> Option<Ty> {
    Some(match n { "bool" => BOOL, "i64" => I64, "i32" => I32, "u8" => U8, "u32" => U32, "u64" => U64, "f64" => F64, "str" => STR, _ => return None })
}

/// Built-ins that only the prelude can call.
fn hidden(n: &str) -> Option<B> {
    Some(match n {
        "_hash" => B::Hash, "_list_dir" => B::ListDir, "_exists" => B::Exists, "_try_read" => B::TryRead, "_env" => B::Env,
        "_now" => B::Now, "_run" => B::Run, "_open" => B::Open,
        _ => return None,
    })
}
fn builtin(n: &str) -> Option<B> {
    Some(match n {
        "print" | "write" => B::Write, "len" => B::Len, "push" => B::Push, "pop" => B::Pop, "clear" => B::Clear,
        "clone" => B::Clone, "str" => B::Str, "append" => B::Append, "substr" => B::Substr, "swap" => B::Swap, "sum" => B::Sum,
        "sqrt" => B::Sqrt, "sin" => B::Sin, "cos" => B::Cos, "exp" => B::Exp, "ln" => B::Ln, "pow" => B::Pow,
        "floor" => B::Floor, "ceil" => B::Ceil, "abs" => B::Abs, "min" => B::Min, "max" => B::Max,
        "assert" => B::Assert, "fail" => B::Fail, "read_file" => B::ReadFile, "write_file" => B::WriteFile, "args" => B::Args,
        "clock" => B::Clock, "input" => B::Input, "parse_int" => B::ParseInt, "parse_float" => B::ParseFloat, "truncate" => B::Truncate,
        _ => return None,
    })
}

impl<'a> Fx<'a> {
    fn local(&mut self, name: &str, ty: Ty, mutable: bool, can_move: bool) -> Local {
        let id = self.locals.len();
        self.locals.push(LocalD { name: name.into(), ty, alias: false });
        self.mutable.push(mutable);
        self.can_move.push(can_move);
        self.loop_depth.push(self.loops.len());
        if let Some(s) = self.scopes.last_mut() { s.insert(name.into(), id); }
        id
    }
    fn lookup(&self, n: &str) -> Option<Local> { self.scopes.iter().rev().find_map(|s| s.get(n).copied()) }
    fn tn(&self, t: Ty) -> String {
        let n = self.g.types.name(t);
        if n.chars().count() > 120 { format!("{}…", n.chars().take(120).collect::<String>()) } else { n }
    }

    fn path(&self, p: &Place) -> Path {
        let (b, mut v) = match self.alias.get(&p.base) { Some((b, v)) => (*b, v.clone()), None => (p.base, vec![]) };
        for x in &p.proj { v.push(match x { Proj::Field(i) => Some(*i), _ => None }); }
        (b, v)
    }

    // ---- statements ----
    fn block(&mut self, b: &[St]) -> Res<Vec<S>> {
        self.scopes.push(HashMap::new());
        let mut v = vec![];
        for s in b { self.stmt(s, &mut v)?; }
        self.scopes.pop();
        Ok(v)
    }
    fn merge(&mut self, a: Flow, b: Flow) {
        self.flow = match (a.dead, b.dead) {
            (true, false) => b,
            (false, true) => a,
            _ => Flow { moved: a.moved.union(&b.moved).copied().collect(), dead: a.dead && b.dead },
        };
    }
    fn body_of_loop(&mut self, body: &[St], line: u32) -> Res<(Vec<S>, LoopCx)> {
        let start = self.flow.moved.clone();
        self.loops.push(LoopCx { depth: self.loops.len(), start, breaks: vec![], has_break: false });
        let b = self.block(body)?;
        if !self.flow.dead { self.check_loop_moves(line)?; }
        match self.loops.pop() { Some(cx) => Ok((b, cx)), None => err(line, "내부 오류: 반복문") }
    }
    /// At the end of an iteration, nothing declared outside may have been newly moved.
    fn check_loop_moves(&self, line: u32) -> Res<()> {
        if let Some(cx) = self.loops.last() {
            for l in &self.flow.moved {
                if !cx.start.contains(l) && self.loop_depth[*l] <= cx.depth {
                    return err(line, format!("{}@을 반복문 안에서 넘겨 버림. 다음 바퀴에는 비어 있음. clone({})을 쓸 것", self.locals[*l].name, self.locals[*l].name));
                }
            }
        }
        Ok(())
    }
    fn after_loop(&mut self, start: Flow, cx: LoopCx, endless: bool) {
        let mut moved = if endless { HashSet::new() } else { start.moved };
        for b in &cx.breaks { moved.extend(b); }
        self.flow = Flow { moved, dead: endless && !cx.has_break };
    }
    fn stmt(&mut self, s: &St, out: &mut Vec<S>) -> Res<()> {
        let line = s.line;
        if self.flow.dead { return err(line, "이 문장은 절대 실행되지 않음"); }
        match &s.k {
            Sk::Let { name, mutable, ty, init } => {
                let want = match ty { Some(t) => Some(self.g.ty(t, &self.env, line)?), None => None };
                let e = self.expr(init, want)?;
                if let Some(t) = want { if e.ty != UNIT { self.expect(&e, t)?; } }
                let e = self.own(e)?;
                if e.ty == UNIT { return err(line, "값이 없는 식은 변수에 넣을 수 없음"); }
                let id = self.local(name, e.ty, *mutable, true);
                out.push(S::Let(id, e));
            }
            Sk::Assign { place, op, val } => {
                if let (Ek::Index(m, k), None) = (&place.k, op) {
                    let mt = self.peek_ty(m)?;
                    if let Some((kt, vt)) = self.g.map_kv(mt) {
                        let v = self.expr(val, Some(vt))?;
                        self.expect(&v, vt)?;
                        let v = self.own(v)?;
                        let p = self.place(m)?;
                        self.writable(&p, line)?;
                        if self.par.as_ref().map_or(false, |x| p.base < x.first_inner && p.proj.is_empty()) { return err(line, "par for에서 바깥 맵을 고칠 수 없음"); }
                        let k = self.expr(k, Some(kt))?;
                        self.expect(&k, kt)?;
                        let args = vec![Arg::Own(v), Arg::Mut(p), Arg::Read(k)];
                        self.conflicts(&args, line)?;
                        let f = self.prelude("_set", vec![kt, vt], line)?;
                        out.push(S::Expr(Expr { k: K::Call(f, args), ty: UNIT, line }));
                        return Ok(());
                    }
                }
                // Whole-variable assignment brings a moved variable back.
                let whole = if let (Ek::Name(n), None) = (&place.k, op) { self.lookup(n) } else { None };
                let want = match whole { Some(l) => Some(self.locals[l].ty), None => Some(self.peek_ty(place)?) };
                let shift = matches!(op, Some(BinOp::Shl | BinOp::Shr));
                let v = self.expr(val, want)?;
                if let Some(l) = whole { self.flow.moved.remove(&l); }
                let p = self.place(place)?;
                self.writable(&p, line)?;
                if let (Some(BinOp::Add), STR) = (op, p.ty) {
                    self.expect(&v, STR)?;
                    let args = vec![Arg::Mut(p), Arg::Read(v)];
                    self.conflicts(&args, line)?;
                    out.push(S::Expr(Expr { k: K::Builtin(B::Append, args), ty: UNIT, line }));
                    return Ok(());
                }
                if !(shift && self.g.types.int(v.ty).is_some()) { self.expect(&v, p.ty)?; }
                if let Some(o) = op { self.bin_ty(*o, p.ty, line)?; }
                let v = self.own(v)?;
                out.push(S::Assign(p, *op, v, line));
            }
            Sk::Expr(e) => {
                let h = self.expr(e, None)?;
                if !matches!(h.k, K::Call(..) | K::Builtin(..)) { return err(line, "이 식은 아무 일도 하지 않음"); }
                if matches!(h.k, K::Builtin(B::Fail, _)) { self.flow.dead = true; }
                out.push(S::Expr(h));
            }
            Sk::If(c, a, b) => {
                let c = self.expr(c, Some(BOOL))?;
                self.expect(&c, BOOL)?;
                let start = self.flow.clone();
                let a = self.block(a)?;
                let fa = std::mem::replace(&mut self.flow, start);
                let b = self.block(b)?;
                let fb = self.flow.clone();
                self.merge(fa, fb);
                out.push(S::If(c, a, b));
            }
            Sk::While(c, body) => {
                let start0 = self.flow.moved.clone();
                let c = self.expr(c, Some(BOOL))?;
                self.expect(&c, BOOL)?;
                if self.flow.moved != start0 { return err(line, "반복 조건에서 변수를 넘겨 버릴 수 없음. clone()을 쓸 것"); }
                let start = self.flow.clone();
                let (b, cx) = self.body_of_loop(body, line)?;
                self.after_loop(start, cx, matches!(c.k, K::Bool(true)));
                out.push(S::While(c, b));
            }
            Sk::ForRange { var, lo, hi, body, par } => {
                let (l, h) = self.pair(lo, hi, None)?;
                if self.g.types.int(l.ty).is_none() { return err(line, "반복 범위는 정수여야 함"); }
                self.expect(&h, l.ty)?;
                let start = self.flow.clone();
                self.scopes.push(HashMap::new());
                let id = self.local(var, l.ty, false, false);
                let saved = if *par {
                    if self.par.is_some() { return err(line, "par for 안에 par for를 또 넣을 수 없음"); }
                    if l.ty != I64 { return err(line, "par for의 범위는 i64여야 함"); }
                    Some(std::mem::replace(&mut self.par, Some(ParCx { var: id, first_inner: id, written: vec![] })))
                } else { None };
                let (b, cx) = self.body_of_loop(body, line)?;
                if let Some(s) = saved {
                    let p = std::mem::replace(&mut self.par, s);
                    if cx.has_break { return err(line, "par for에서는 break를 쓸 수 없음"); }
                    if let Some(p) = p { par_reads(&b, &p, &self.alias, line)?; }
                }
                self.scopes.pop();
                self.after_loop(start, cx, false);
                out.push(S::For { var: id, lo: l, hi: h, body: b, par: *par });
            }
            Sk::ForIn { idx, var, seq, body } => {
                let whole = self.stable(seq, out)?;
                let map = self.g.map_kv(whole.ty);
                let mut p = whole.clone();
                let mut vals = None;
                if let Some((kt, vt)) = map {
                    let mut v = whole.clone();
                    p.proj.push(Proj::Field(0));
                    p.ty = self.g.types.intern(T::Arr(kt));
                    v.proj.push(Proj::Field(1));
                    v.ty = self.g.types.intern(T::Arr(vt));
                    vals = Some(v);
                }
                let Some(et) = self.g.types.elem(p.ty) else { return err(line, format!("{}@은 하나씩 꺼낼 수 없음", self.tn(p.ty))) };
                let start = self.flow.clone();
                self.scopes.push(HashMap::new());
                let whole_path = self.path(&whole);
                self.frozen.push(whole_path);
                // `for i, x in array` counts; `for k, v in map` walks the values too.
                let (mut hidx, mut second, mut first) = (None, None, var);
                if let Some(i) = idx {
                    match vals {
                        None => hidx = Some(self.local(i, I64, false, false)),
                        Some(v) => {
                            first = i;
                            let vt = self.g.types.elem(v.ty).unwrap_or(I64);
                            let l = self.walked(var, vt, &v);
                            second = Some((l, v));
                        }
                    }
                }
                let id = self.walked(first, et, &p);
                let (b, cx) = self.body_of_loop(body, line)?;
                self.frozen.pop();
                self.scopes.pop();
                self.after_loop(start, cx, false);
                out.push(S::ForIn { idx: hidx, var: id, seq: p, second, body: b });
            }
            Sk::Match(e, arms) => {
                let p = self.stable(e, out)?;
                let T::Enum(eid) = self.g.types.list[p.ty] else { return err(line, format!("match는 enum에만 씀. 받은 타입: {}", self.tn(p.ty))) };
                let vars = self.g.types.enums[eid].variants.clone();
                let start = self.flow.clone();
                let mut acc: Option<Flow> = None;
                let mut seen = vec![false; vars.len()];
                let mut has_else = false;
                let mut harms = vec![];
                let root = self.path(&p);
                self.frozen.push(root.clone());
                for a in arms {
                    if has_else { return err(a.line, "else 다음에는 항목이 올 수 없음"); }
                    self.flow = start.clone();
                    self.scopes.push(HashMap::new());
                    let mut binds = vec![];
                    let vi = match &a.variant {
                        None => { has_else = true; None }
                        Some(n) => {
                            let Some(i) = vars.iter().position(|v| v.0 == *n) else { return err(a.line, format!("{}에 {n}@이 없음", self.tn(p.ty))) };
                            if std::mem::replace(&mut seen[i], true) { return err(a.line, format!("{n}@이 두 번 나옴")); }
                            if a.binds.len() != vars[i].1.len() { return err(a.line, format!("{n}에는 값이 {}개 있음", vars[i].1.len())); }
                            for (j, (b, t)) in a.binds.iter().zip(&vars[i].1).enumerate() {
                                let id = self.local(b, *t, false, false);
                                if !self.g.types.scalar(*t) {
                                    self.locals[id].alias = true;
                                    let mut path = root.clone();
                                    path.1.push(Some(j));
                                    self.alias.insert(id, path);
                                }
                                binds.push(id);
                            }
                            Some(i)
                        }
                    };
                    let body = self.block(&a.body)?;
                    self.scopes.pop();
                    harms.push((vi, binds, body));
                    let f = self.flow.clone();
                    match acc.take() { None => {} Some(o) => { self.merge(o, f); } }
                    acc = Some(self.flow.clone());
                }
                self.frozen.pop();
                if !has_else {
                    if let Some(i) = seen.iter().position(|s| !s) { return err(line, format!("match에 {}@이 빠짐", vars[i].0)); }
                }
                if let Some(f) = acc { self.flow = f; }
                out.push(S::Match(p, harms));
            }
            Sk::Return(e) => {
                if self.par.is_some() { return err(line, "par for에서는 return을 쓸 수 없음"); }
                let h = match e {
                    None => { if self.ret != UNIT { return err(line, format!("{} 값을 돌려줘야 함", self.tn(self.ret))); } None }
                    Some(e) => {
                        if self.ret == UNIT { return err(line, "이 함수는 값을 돌려주지 않음. '-> 타입'을 붙일 것"); }
                        let h = self.expr(e, Some(self.ret))?;
                        self.expect(&h, self.ret)?;
                        Some(self.own(h)?)
                    }
                };
                self.flow.dead = true;
                out.push(S::Return(h));
            }
            Sk::Break | Sk::Continue => {
                let brk = matches!(s.k, Sk::Break);
                if self.loops.is_empty() { return err(line, "break와 continue는 반복문 안에서만 씀"); }
                if !brk { self.check_loop_moves(line)?; }
                let m = self.flow.moved.clone();
                if let Some(cx) = self.loops.last_mut() { if brk { cx.breaks.push(m); cx.has_break = true; } }
                self.flow.dead = true;
                out.push(if brk { S::Break } else { S::Continue });
            }
            Sk::Block(b) => { let b = self.block(b)?; out.push(S::Block(b)); }
        }
        Ok(())
    }
    /// The variable that stands for each element of `seq` in turn.
    fn walked(&mut self, name: &str, t: Ty, seq: &Place) -> Local {
        let id = self.local(name, t, false, false);
        if !self.g.types.scalar(t) {
            let mut path = self.path(seq);
            path.1.push(None);
            self.locals[id].alias = true;
            self.alias.insert(id, path);
        }
        id
    }
    fn prelude(&mut self, n: &str, args: Vec<Ty>, line: u32) -> Res<usize> {
        match self.g.fdef.get(&(PRELUDE, n.to_string())) { Some(at) => { let at = *at; self.g.inst_fn(at, args, line) } None => err(line, format!("내부 오류: {n}")) }
    }
    /// A place that lives as long as the statement using it.
    fn stable(&mut self, e: &Ex, out: &mut Vec<S>) -> Res<Place> {
        let line = e.line;
        let h = self.expr(e, None)?;
        if let K::Read(p) = h.k { return Ok(p); }
        if h.ty == UNIT { return err(line, "값이 없는 식"); }
        let h = self.own(h)?;
        let ty = h.ty;
        let id = self.local(" tmp", ty, false, false);
        out.push(S::Let(id, h));
        Ok(Place { base: id, proj: vec![], ty })
    }

    // ---- places ----
    fn peek_ty(&mut self, e: &Ex) -> Res<Ty> {
        match &e.k {
            Ek::Name(n) => match self.lookup(n) { Some(l) => Ok(self.locals[l].ty), None => err(e.line, format!("모르는 이름: {n}")) },
            Ek::Field(b, n) => {
                let t = self.peek_ty(b)?;
                Ok(self.field(t, n, e.line)?.1)
            }
            Ek::Index(b, _) => {
                let t = self.peek_ty(b)?;
                if let Some((_, v)) = self.g.map_kv(t) { return Ok(v); }
                match self.g.types.elem(t) { Some(t) => Ok(t), None => err(e.line, format!("{}에는 [번호]를 쓸 수 없음", self.tn(t))) }
            }
            _ => err(e.line, "여기에는 값을 넣을 수 없음"),
        }
    }
    fn field(&self, t: Ty, n: &str, line: u32) -> Res<(usize, Ty)> {
        if let T::Struct(s) = self.g.types.list[t] {
            if private(n) && self.g.types.structs[s].origin.0 != self.env.module { return err(line, format!("{n}@은 밖에서 볼 수 없는 필드")); }
            if let Some(i) = self.g.types.structs[s].fields.iter().position(|f| f.0 == n) {
                return Ok((i, self.g.types.structs[s].fields[i].1));
            }
        }
        err(line, format!("{}에 {n} 필드가 없음", self.tn(t)))
    }
    fn place(&mut self, e: &Ex) -> Res<Place> {
        match &e.k {
            Ek::Name(n) => {
                let Some(l) = self.lookup(n) else { return err(e.line, format!("모르는 이름: {n}")) };
                if self.flow.moved.contains(&l) { return err(e.line, format!("{n}@은 이미 다른 곳에 넘겨서 비어 있음. 넘기기 전에 clone({n})을 쓸 것")); }
                Ok(Place { base: l, proj: vec![], ty: self.locals[l].ty })
            }
            Ek::Field(b, n) => {
                let mut p = self.place(b)?;
                let (i, t) = self.field(p.ty, n, e.line)?;
                p.proj.push(Proj::Field(i));
                p.ty = t;
                Ok(p)
            }
            Ek::Index(b, ix) => {
                let mut p = self.place(b)?;
                if let Some((kt, vt)) = self.g.map_kv(p.ty) {
                    let k = self.expr(ix, Some(kt))?;
                    self.expect(&k, kt)?;
                    let mut fx = vec![];
                    self.effects(&k, &mut fx);
                    let me = self.path(&p);
                    if fx.iter().any(|f| overlap(f, &me)) { return err(e.line, "열쇠를 계산하면서 같은 맵을 고칠 수 없음. 열쇠를 먼저 변수에 담을 것"); }
                    let f = self.prelude("_find", vec![kt, vt], e.line)?;
                    let c = Expr { k: K::Call(f, vec![Arg::Read(k)]), ty: I64, line: e.line };
                    p.proj.push(Proj::Key(Box::new(c), e.line));
                    p.ty = vt;
                    return Ok(p);
                }
                let Some(t) = self.g.types.elem(p.ty) else { return err(e.line, format!("{}에는 [번호]를 쓸 수 없음", self.tn(p.ty))) };
                let i = self.expr(ix, Some(I64))?;
                if self.g.types.int(i.ty).is_none() { return err(e.line, format!("번호는 정수여야 함. 받은 타입: {}", self.tn(i.ty))); }
                let mut fx = vec![];
                self.effects(&i, &mut fx);
                let me = self.path(&p);
                if fx.iter().any(|f| overlap(f, &me)) { return err(e.line, "번호를 계산하면서 같은 배열을 고칠 수 없음. 번호를 먼저 변수에 담을 것"); }
                p.proj.push(Proj::Index(Box::new(i), e.line));
                p.ty = t;
                Ok(p)
            }
            _ => err(e.line, "변수에 먼저 담아야 함"),
        }
    }
    fn writable(&mut self, p: &Place, line: u32) -> Res<()> {
        let n = self.locals[p.base].name.clone();
        if !self.mutable[p.base] { return err(line, format!("{n}@은 고칠 수 없음. var로 만들거나 mut 인자로 받을 것")); }
        let me = self.path(p);
        if self.frozen.iter().any(|f| overlap(f, &me)) { return err(line, format!("{n}@을 훑는 중에는 {n}@을 고칠 수 없음")); }
        if let Some(par) = &mut self.par {
            if p.base < par.first_inner {
                let ok = matches!(p.proj.first(), Some(Proj::Index(i, _)) if matches!(&i.k, K::Read(q) if q.base == par.var && q.proj.is_empty()));
                if !ok { return err(line, format!("par for에서 바깥 변수 {n}@은 {n}[{}] 자리만 고칠 수 있음", self.locals[par.var].name)); }
                if self.locals[p.base].ty == STR { return err(line, "par for에서 문자열은 고칠 수 없음"); }
                if !par.written.iter().any(|w| w.0 == p.base) { par.written.push((p.base, n)); }
            }
        }
        Ok(())
    }
    /// Turn an expression into one that gives up ownership of its value.
    fn own(&mut self, e: Expr) -> Res<Expr> {
        if self.g.types.copy(e.ty) { return Ok(e); }
        let K::Read(p) = &e.k else { return Ok(e) };
        let n = self.locals[p.base].name.clone();
        if !p.proj.is_empty() { return err(e.line, format!("{n}의 일부만 떼어 넘길 수 없음. clone(...)을 쓸 것")); }
        if !self.can_move[p.base] { return err(e.line, format!("{n}@은 빌려 온 값이라 넘길 수 없음. clone({n})을 쓸 것")); }
        let me = self.path(p);
        if self.frozen.iter().any(|f| overlap(f, &me)) { return err(e.line, format!("{n}@을 훑는 중에는 넘길 수 없음")); }
        if let Some(par) = &self.par { if p.base < par.first_inner { return err(e.line, format!("par for에서 바깥 변수 {n}@을 넘길 수 없음")); } }
        let b = p.base;
        self.flow.moved.insert(b);
        Ok(Expr { k: K::Move(b), ty: e.ty, line: e.line })
    }

    // ---- exclusive access ----
    /// Places changed or emptied while evaluating `e`.
    fn effects(&self, e: &Expr, out: &mut Vec<Path>) {
        match &e.k {
            K::Move(l) => out.push((*l, vec![])),
            K::Read(p) => self.place_effects(p, out),
            K::Bin(_, a, b) | K::Rep(a, b) => { self.effects(a, out); self.effects(b, out); }
            K::Un(_, a) | K::Cast(a) => self.effects(a, out),
            K::Struct(v) | K::Enum(_, v) | K::Arr(v) => for x in v { self.effects(x, out); },
            K::Call(_, a) | K::Builtin(_, a) => for x in a { self.arg_effects(x, out); },
            K::Int(_) | K::Float(_) | K::Bool(_) | K::Str(_) => {}
        }
    }
    fn place_effects(&self, p: &Place, out: &mut Vec<Path>) {
        for x in &p.proj { if let Proj::Index(i, _) | Proj::Key(i, _) = x { self.effects(i, out); } }
    }
    fn arg_effects(&self, a: &Arg, out: &mut Vec<Path>) {
        match a {
            Arg::Read(e) | Arg::Own(e) => self.effects(e, out),
            Arg::Mut(p) => { out.push(self.path(p)); self.place_effects(p, out); }
        }
    }
    /// No argument may refer to something another argument changes.
    fn conflicts(&self, args: &[Arg], line: u32) -> Res<()> {
        let held: Vec<Option<Path>> = args.iter().map(|a| match a {
            Arg::Read(Expr { k: K::Read(p), ty, .. }) if !self.g.types.scalar(*ty) => Some(self.path(p)),
            Arg::Mut(p) => Some(self.path(p)),
            _ => None,
        }).collect();
        for (i, a) in args.iter().enumerate() {
            let mut fx = vec![];
            self.arg_effects(a, &mut fx);
            for (j, h) in held.iter().enumerate() {
                if let (true, Some(h)) = (i != j, h) {
                    if fx.iter().any(|f| overlap(f, h)) {
                        return err(line, format!("{}@을 한 번에 읽으면서 고칠 수 없음. 하나를 먼저 변수에 담을 것", self.locals[h.0].name));
                    }
                }
            }
        }
        Ok(())
    }

    // ---- expressions ----
    fn expect(&self, e: &Expr, t: Ty) -> Res<()> {
        if e.ty == t { return Ok(()); }
        let hint = if self.g.types.scalar(e.ty) && self.g.types.scalar(t) && e.ty > BOOL && t > BOOL { format!(". 바꾸려면 'as {}'를 붙일 것", self.tn(t)) } else { String::new() };
        err(e.line, format!("{}@이 필요한데 {}@을 받음{hint}", self.tn(t), self.tn(e.ty)))
    }
    fn is_lit(&self, e: &Ex) -> bool {
        match &e.k {
            Ek::Int(_) => true,
            Ek::Name(n) => self.lookup(n).is_none() && self.constant(n).map_or(false, |c| matches!(c.k, Ek::Int(_))),
            Ek::Bin(o, a, b) => !matches!(o, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) && self.is_lit(a) && self.is_lit(b),
            Ek::Un(_, a) => self.is_lit(a),
            _ => false,
        }
    }
    /// Check two operands that should have one type; literals follow the other side.
    fn pair(&mut self, a: &Ex, b: &Ex, want: Option<Ty>) -> Res<(Expr, Expr)> {
        if want.is_none() && self.is_lit(a) && !self.is_lit(b) {
            // A literal has no effects, so checking it second keeps the order of evaluation.
            let r = self.expr(b, None)?;
            let l = self.expr(a, Some(r.ty))?;
            return Ok((l, r));
        }
        let l = self.expr(a, want)?;
        let r = self.expr(b, Some(l.ty))?;
        Ok((l, r))
    }
    fn bin_ty(&self, op: BinOp, t: Ty, line: u32) -> Res<Ty> {
        use BinOp::*;
        let int = self.g.types.int(t).is_some();
        let ok = match op {
            Add | Sub | Mul | Div => int || t == F64,
            Rem | AddW | SubW | MulW | Shl | Shr => int,
            And | Or | Xor => int || t == BOOL,
            Eq | Ne => self.g.types.scalar(t) && t != UNIT || t == STR,
            Lt | Le | Gt | Ge => int || t == F64 || t == STR,
            LAnd | LOr => t == BOOL,
        };
        if !ok { return err(line, format!("{}에는 이 연산을 쓸 수 없음", self.tn(t))); }
        Ok(if matches!(op, Eq | Ne | Lt | Le | Gt | Ge) { BOOL } else { t })
    }
    fn expr(&mut self, e: &Ex, want: Option<Ty>) -> Res<Expr> {
        let line = e.line;
        let mk = |k, ty| Ok(Expr { k, ty, line });
        match &e.k {
            Ek::Int(v) => {
                let t = want.unwrap_or(I64);
                if t == F64 && v.unsigned_abs() <= 1 << 53 { return mk(K::Float(*v as f64), F64); }
                let t = if self.g.types.int(t).is_some() { t } else { I64 };
                let (b, s) = self.g.types.int(t).unwrap_or((64, true));
                let (lo, hi) = int_range(b, s);
                if *v < lo || *v > hi { return err(line, format!("{v}@은 {}에 안 들어감 ({lo}..{hi})", self.tn(t))); }
                mk(K::Int(*v), t)
            }
            Ek::Float(v) => mk(K::Float(*v), F64),
            Ek::Bool(v) => mk(K::Bool(*v), BOOL),
            Ek::Str(b) => mk(K::Str(b.clone()), STR),
            Ek::Interp(v) => {
                let args = self.pieces(v)?;
                self.conflicts(&args, line)?;
                mk(K::Builtin(B::Concat, args), STR)
            }
            Ek::Name(n) => {
                if self.lookup(n).is_none() {
                    if let Some(c) = self.constant(n) {
                        let c = Ex { k: c.k.clone(), line };
                        return self.expr(&c, want);
                    }
                }
                let p = self.place(e)?;
                let ty = p.ty;
                mk(K::Read(p), ty)
            }
            Ek::Field(b, n) => {
                if let Some(d) = self.enum_name(b) { return self.variant(d, n, &[], want, line); }
                if let Some(m) = self.module_name(b) {
                    if private(n) { return err(line, format!("{n}@은 다른 파일에서 볼 수 없는 이름")); }
                    let Some(c) = self.g.consts.get(&(m, n.clone())) else { return err(line, format!("불러온 파일에 {n} 상수가 없음")) };
                    let c = Ex { k: c.k.clone(), line };
                    return self.expr(&c, want);
                }
                let p = self.place(e)?;
                let ty = p.ty;
                mk(K::Read(p), ty)
            }
            Ek::Index(..) => {
                let p = self.place(e)?;
                let ty = p.ty;
                mk(K::Read(p), ty)
            }
            Ek::Bin(op, a, b) => self.bin(*op, a, b, want, line),
            Ek::Un(op, a) => {
                let x = self.expr(a, want)?;
                let ok = match op {
                    UnOp::Neg => x.ty == F64 || self.g.types.int(x.ty).map_or(false, |i| i.1),
                    UnOp::Not => x.ty == BOOL,
                    UnOp::BitNot => self.g.types.int(x.ty).is_some(),
                };
                if !ok { return err(line, format!("{}에는 이 연산을 쓸 수 없음", self.tn(x.ty))); }
                let ty = x.ty;
                mk(K::Un(*op, Box::new(x)), ty)
            }
            Ek::Cast(a, t) => {
                let t = self.g.ty(t, &self.env, line)?;
                let x = self.expr(a, if self.is_lit(a) { Some(t) } else { None })?;
                let num = |t: Ty| t >= I64 && t <= F64;
                if !(num(x.ty) && num(t)) && !(x.ty == BOOL && t >= I64 && t < F64) { return err(line, format!("{}@을 {}로 바꿀 수 없음", self.tn(x.ty), self.tn(t))); }
                mk(K::Cast(Box::new(x)), t)
            }
            Ek::Mut(_) => err(line, "mut는 함수에 넘길 때만 씀"),
            Ek::Arr(v) => {
                let et = want.and_then(|t| if let T::Arr(e) = self.g.types.list[t] { Some(e) } else { None });
                if v.is_empty() {
                    return match (et, want) { (Some(_), Some(w)) => mk(K::Arr(vec![]), w), _ => err(line, "빈 배열은 타입을 적어야 함. 예: var a: [i64] = []") };
                }
                let mut et = et;
                let mut out = vec![];
                for x in v {
                    let h = self.expr(x, et)?;
                    if let Some(t) = et { self.expect(&h, t)?; }
                    if h.ty == UNIT { return err(line, "값이 없는 식은 배열에 넣을 수 없음"); }
                    et = Some(h.ty);
                    out.push(self.own(h)?);
                }
                let t = self.g.types.intern(T::Arr(et.unwrap_or(I64)));
                mk(K::Arr(out), t)
            }
            Ek::Rep(x, n) => {
                let et = want.and_then(|t| if let T::Arr(e) = self.g.types.list[t] { Some(e) } else { None });
                let h = self.expr(x, et)?;
                if h.ty == UNIT { return err(line, "값이 없는 식은 배열에 넣을 수 없음"); }
                let h = self.own(h)?;
                let n = self.expr(n, Some(I64))?;
                self.expect(&n, I64)?;
                let t = self.g.types.intern(T::Arr(h.ty));
                mk(K::Rep(Box::new(h), Box::new(n)), t)
            }
            Ek::Struct(module, name, fs) => {
                let d = match self.g.find_type(&self.env, module.as_deref(), name, line)? { Found::Def(d @ TDef::Struct(_)) => d, _ => return err(line, format!("{name}@은 struct가 아님")) };
                let TDef::Struct(at) = d else { return err(line, "내부 오류: struct") };
                let mods = self.g.mods.clone();
                let decl = &mods[at.0].structs[at.1];
                // Fields must be written in order, so evaluation order is what you read.
                if fs.len() != decl.fields.len() || fs.iter().zip(&decl.fields).any(|(a, b)| a.0 != b.0) {
                    return err(line, format!("{name}의 필드를 선언한 순서대로 전부 적을 것: {}", decl.fields.iter().map(|d| d.0.as_str()).collect::<Vec<_>>().join(", ")));
                }
                if at.0 != self.env.module && decl.fields.iter().any(|f| private(&f.0)) { return err(line, format!("{name}@은 밖에서 직접 만들 수 없음. 숨은 필드가 있음")); }
                let mut got = self.args_of(want, d);
                let mut out = vec![];
                for ((_, x), (_, ft)) in fs.iter().zip(&decl.fields) { out.push(self.fit(x, ft, at.0, &decl.tps, &mut got, line)?); }
                let args = self.all_known(&decl.tps, &got, line)?;
                let t = self.g.inst_type(d, args, line)?;
                mk(K::Struct(out), t)
            }
            Ek::MCall(b, n, args) => {
                if let Some(d) = self.enum_name(b) { return self.variant(d, n, args, want, line); }
                if let Some(m) = self.module_name(b) {
                    if private(n) { return err(line, format!("{n}@은 다른 파일에서 부를 수 없음")); }
                    let Some(at) = self.g.fdef.get(&(m, n.clone())).copied() else { return err(line, format!("불러온 파일에 {n} 함수가 없음")) };
                    return self.call_at(at, n, args, want, line);
                }
                let mut a = vec![(**b).clone()];
                a.extend(args.iter().cloned());
                self.call(n, &a, want, line)
            }
            Ek::Call(n, args) => self.call(n, args, want, line),
        }
    }
    fn constant(&self, n: &str) -> Option<&Ex> { self.g.consts.get(&(self.env.module, n.to_string())) }
    fn module_name(&self, e: &Ex) -> Option<usize> {
        let Ek::Name(n) = &e.k else { return None };
        if self.lookup(n).is_some() { return None; }
        self.g.link(self.env.module, n)
    }
    fn enum_name(&self, e: &Ex) -> Option<TDef> {
        let (m, n) = match &e.k {
            Ek::Name(n) if self.lookup(n).is_none() => (None, n),
            Ek::Field(b, n) if self.module_name(b).is_some() => if let Ek::Name(m) = &b.k { (Some(m.as_str()), n) } else { return None },
            _ => return None,
        };
        match self.g.find_type(&self.env, m, n, 0) { Ok(Found::Def(d @ TDef::Enum(_))) => Some(d), _ => None }
    }
    /// Type arguments already settled by the type the surroundings expect.
    fn args_of(&self, want: Option<Ty>, d: TDef) -> HashMap<String, Ty> {
        let Some(w) = want else { return HashMap::new() };
        let (o, a) = match &self.g.types.list[w] {
            T::Struct(i) => (TDef::Struct(self.g.types.structs[*i].origin), &self.g.types.structs[*i].args),
            T::Enum(i) => (TDef::Enum(self.g.types.enums[*i].origin), &self.g.types.enums[*i].args),
            _ => return HashMap::new(),
        };
        if o == d { self.g.tparams(d).iter().cloned().zip(a.iter().copied()).collect() } else { HashMap::new() }
    }
    /// Check a value for a slot declared as `t`, learning type parameters from it.
    fn fit(&mut self, x: &Ex, t: &TyE, module: usize, tps: &[String], got: &mut HashMap<String, Ty>, line: u32) -> Res<Expr> {
        let want = self.g.known(t, module, tps, got, line)?;
        let h = self.expr(x, want)?;
        if h.ty == UNIT { return err(x.line, "값이 없는 식"); }
        self.g.unify(t, h.ty, module, tps, got);
        let Some(want) = self.g.known(t, module, tps, got, line)? else { return err(x.line, format!("{}@은 이 자리에 맞지 않음", self.tn(h.ty))) };
        self.expect(&h, want)?;
        self.own(h)
    }
    fn all_known(&self, tps: &[String], got: &HashMap<String, Ty>, line: u32) -> Res<Vec<Ty>> {
        let mut v = vec![];
        for p in tps { match got.get(p) { Some(t) => v.push(*t), None => return err(line, format!("{p} 타입을 알 수 없음. 변수에 타입을 적을 것. 예: let x: 타입 = ...")) } }
        Ok(v)
    }
    fn variant(&mut self, d: TDef, n: &str, args: &[Ex], want: Option<Ty>, line: u32) -> Res<Expr> {
        let TDef::Enum(at) = d else { return err(line, "내부 오류: enum") };
        let mods = self.g.mods.clone();
        let decl = &mods[at.0].enums[at.1];
        let Some(i) = decl.variants.iter().position(|v| v.0 == n) else { return err(line, format!("{}에 {n}@이 없음", decl.name)) };
        let tys = &decl.variants[i].1;
        if tys.len() != args.len() { return err(line, format!("{n}에는 값이 {}개 필요함", tys.len())); }
        let mut got = self.args_of(want, d);
        let mut out = vec![];
        for (a, t) in args.iter().zip(tys) { out.push(self.fit(a, t, at.0, &decl.tps, &mut got, line)?); }
        let targs = self.all_known(&decl.tps, &got, line)?;
        let t = self.g.inst_type(d, targs, line)?;
        Ok(Expr { k: K::Enum(i, out), ty: t, line })
    }
    fn bin(&mut self, op: BinOp, a: &Ex, b: &Ex, want: Option<Ty>, line: u32) -> Res<Expr> {
        use BinOp::*;
        if matches!(op, LAnd | LOr) {
            let l = self.expr(a, Some(BOOL))?;
            self.expect(&l, BOOL)?;
            let before = self.flow.moved.clone();
            let r = self.expr(b, Some(BOOL))?;
            self.expect(&r, BOOL)?;
            if self.flow.moved != before { return err(line, "&&와 || 오른쪽에서는 변수를 넘길 수 없음"); }
            return Ok(Expr { k: K::Bin(op, Box::new(l), Box::new(r)), ty: BOOL, line });
        }
        let cmp = matches!(op, Eq | Ne | Lt | Le | Gt | Ge);
        if matches!(op, Shl | Shr) {
            let l = self.expr(a, want)?;
            let r = self.expr(b, None)?;
            if self.g.types.int(l.ty).is_none() || self.g.types.int(r.ty).is_none() { return err(line, "밀기 연산은 정수에만 씀"); }
            let ty = l.ty;
            return Ok(Expr { k: K::Bin(op, Box::new(l), Box::new(r)), ty, line });
        }
        let hint = if cmp || !want.map_or(false, |w| self.g.types.int(w).is_some() || w == F64) { None } else { want };
        // A hint only matters for literals; typed operands keep their own type.
        let (l, r) = self.pair(a, b, if self.is_lit(a) && self.is_lit(b) { hint } else { None })?;
        self.expect(&r, l.ty)?;
        let ty = l.ty;
        let rt = if ty == STR && op == Add { STR } else { self.bin_ty(op, ty, line)? };
        if ty == STR {
            let args = vec![Arg::Read(l), Arg::Read(r)];
            self.conflicts(&args, line)?;
            if op == Add { return Ok(Expr { k: K::Builtin(B::Concat, args), ty: STR, line }); }
            let mut it = args.into_iter();
            if let (Some(Arg::Read(l)), Some(Arg::Read(r))) = (it.next(), it.next()) {
                return Ok(Expr { k: K::Bin(op, Box::new(l), Box::new(r)), ty: BOOL, line });
            }
            return err(line, "내부 오류: 문자열 비교");
        }
        Ok(Expr { k: K::Bin(op, Box::new(l), Box::new(r)), ty: rt, line })
    }
    fn printable(&self, e: &Expr) -> Res<()> {
        if (self.g.types.scalar(e.ty) && e.ty != UNIT) || e.ty == STR { Ok(()) } else { err(e.line, format!("{}@은 바로 글자로 바꿀 수 없음", self.tn(e.ty))) }
    }
    fn pieces(&mut self, v: &[Ex]) -> Res<Vec<Arg>> {
        let mut out = vec![];
        for x in v {
            if let Ek::Interp(inner) = &x.k { out.extend(self.pieces(inner)?); continue; }
            let h = self.expr(x, None)?;
            self.printable(&h)?;
            out.push(Arg::Read(h));
        }
        Ok(out)
    }
    fn call(&mut self, n: &str, args: &[Ex], want: Option<Ty>, line: u32) -> Res<Expr> {
        if let Some(at) = self.g.fdef.get(&(self.env.module, n.to_string())).copied() { return self.call_at(at, n, args, want, line); }
        if self.env.module == PRELUDE { if let Some(b) = hidden(n) { return self.builtin(b, n, args, want, line); } }
        if let Some(b) = builtin(n) { return self.builtin(b, n, args, want, line); }
        match self.g.fdef.get(&(PRELUDE, n.to_string())).copied() {
            Some(at) if !private(n) => self.call_at(at, n, args, want, line),
            _ => err(line, format!("모르는 함수: {n}")),
        }
    }
    fn call_at(&mut self, at: At, n: &str, args: &[Ex], want: Option<Ty>, line: u32) -> Res<Expr> {
        let mods = self.g.mods.clone();
        let f = &mods[at.0].fns[at.1];
        if f.params.len() != args.len() { return err(line, format!("{n}@은 값을 {}개 받음. {}개를 넘김", f.params.len(), args.len())); }
        let mut got = HashMap::new();
        if let (Some(w), Some(r), false) = (want, &f.ret, f.tps.is_empty()) { self.g.unify(r, w, at.0, &f.tps, &mut got); }
        // Plain numbers take their type from the other arguments. They have no effects, so
        // checking them last does not change the order in which things happen.
        let late = |s: &Self, a: &Ex| !f.tps.is_empty() && s.is_lit(a);
        let order: Vec<usize> = (0..args.len()).filter(|i| !late(self, &args[*i])).chain((0..args.len()).filter(|i| late(self, &args[*i]))).collect();
        let mut slots: Vec<Option<Arg>> = args.iter().map(|_| None).collect();
        for i in order {
            let (a, p) = (&args[i], &f.params[i]);
            let t = self.g.known(&p.ty, at.0, &f.tps, &got, line)?;
            let arg = match (p.mode, &a.k) {
                (Mode::Mut, Ek::Mut(x)) => { let p = self.place(x)?; self.writable(&p, a.line)?; Arg::Mut(p) }
                (Mode::Mut, _) => return err(a.line, format!("{n}@이 이 값을 고침. 앞에 mut를 붙일 것")),
                (_, Ek::Mut(_)) => return err(a.line, format!("{n}@은 이 값을 고치지 않음. mut를 뺄 것")),
                _ => Arg::Read(self.expr(a, t)?),
            };
            let real = match &arg { Arg::Mut(p) => p.ty, Arg::Read(e) | Arg::Own(e) => e.ty };
            if real == UNIT { return err(a.line, "값이 없는 식은 넘길 수 없음"); }
            self.g.unify(&p.ty, real, at.0, &f.tps, &mut got);
            if let Some(t) = self.g.known(&p.ty, at.0, &f.tps, &got, line)? {
                if t != real { self.expect(&Expr { k: K::Bool(false), ty: real, line: a.line }, t)?; }
            }
            slots[i] = Some(match arg { Arg::Read(e) if p.mode == Mode::Own => Arg::Own(self.own(e)?), x => x });
        }
        let targs = self.all_known(&f.tps, &got, line)?;
        let fid = self.g.inst_fn(at, targs, line)?;
        let Some(out) = slots.into_iter().collect::<Option<Vec<Arg>>>() else { return err(line, "내부 오류: 인자") };
        // A shape mismatch such as [T] against i64 leaves nothing to learn; catch it here.
        for ((a, (_, t)), x) in out.iter().zip(&self.g.sigs[fid].params).zip(args) {
            let real = match a { Arg::Mut(p) => p.ty, Arg::Read(e) | Arg::Own(e) => e.ty };
            if real != *t { return err(x.line, format!("{}@이 필요한데 {}@을 받음", self.tn(*t), self.tn(real))); }
        }
        self.conflicts(&out, line)?;
        Ok(Expr { k: K::Call(fid, out), ty: self.g.sigs[fid].ret, line })
    }
    fn builtin(&mut self, b: B, n: &str, args: &[Ex], want: Option<Ty>, line: u32) -> Res<Expr> {
        let count = |lo: usize, hi: usize| if args.len() < lo || args.len() > hi { err(line, format!("{n}에 넘긴 값의 개수가 틀림 ({}개)", args.len())) } else { Ok(()) };
        let mk = |k: Vec<Arg>, ty| Ok(Expr { k: K::Builtin(b, k), ty, line });
        let r = match b {
            B::Write => {
                let mut out: Vec<Arg> = vec![];
                let lit = |s: &str| Arg::Read(Expr { k: K::Str(s.into()), ty: STR, line });
                for (i, a) in args.iter().enumerate() {
                    if i > 0 && n == "print" { out.push(lit(" ")); }
                    out.extend(self.pieces(std::slice::from_ref(a))?);
                }
                if n == "print" { out.push(lit("\n")); }
                mk(out, UNIT)
            }
            B::Len => {
                count(1, 1)?;
                let mut e = self.expr(&args[0], None)?;
                if let Some((kt, _)) = self.g.map_kv(e.ty) {
                    let K::Read(p) = &mut e.k else { return err(line, "맵을 먼저 변수에 담을 것") };
                    p.proj.push(Proj::Field(0));
                    p.ty = self.g.types.intern(T::Arr(kt));
                    e.ty = p.ty;
                }
                self.seq(&e)?; mk(vec![Arg::Read(e)], I64) }
            B::Push | B::Pop | B::Clear | B::Append | B::Swap | B::Truncate => {
                count(1, 3)?;
                let Ek::Mut(x) = &args[0].k else { return err(line, format!("{n}@은 배열을 고침. {n}(mut 배열, ...)로 쓸 것")) };
                let p = self.place(x)?;
                self.writable(&p, line)?;
                if let Some(par) = &self.par { if p.base < par.first_inner && p.proj.is_empty() { return err(line, "par for에서 바깥 배열의 길이를 바꿀 수 없음"); } }
                if let (B::Clear, Some((k, v))) = (b, self.g.map_kv(p.ty)) {
                    let f = self.prelude("_clear", vec![k, v], line)?;
                    return Ok(Expr { k: K::Call(f, vec![Arg::Mut(p)]), ty: UNIT, line });
                }
                let Some(et) = self.g.types.elem(p.ty) else { return err(line, format!("{n}@은 배열에 씀. 받은 타입: {}", self.tn(p.ty))) };
                let pty = p.ty;
                let mut out = vec![Arg::Mut(p)];
                let ty = match b {
                    B::Push => { count(2, 2)?; let e = self.expr(&args[1], Some(et))?; self.expect(&e, et)?; out.push(Arg::Own(self.own(e)?)); UNIT }
                    B::Pop => { count(1, 1)?; et }
                    B::Clear => { count(1, 1)?; UNIT }
                    B::Truncate => { count(2, 2)?; let e = self.expr(&args[1], Some(I64))?; self.expect(&e, I64)?; out.push(Arg::Read(e)); UNIT }
                    B::Append => {
                        count(2, 2)?;
                        let e = self.expr(&args[1], Some(pty))?;
                        self.expect(&e, pty)?;
                        if !self.g.types.copy(et) { return err(line, "append는 숫자나 글자 배열에만 씀. push를 쓸 것"); }
                        out.push(Arg::Read(e));
                        UNIT
                    }
                    _ => {
                        count(3, 3)?;
                        for a in &args[1..] { let e = self.expr(a, Some(I64))?; self.expect(&e, I64)?; out.push(Arg::Read(e)); }
                        UNIT
                    }
                };
                mk(out, ty)
            }
            B::Clone => {
                count(1, 1)?;
                let e = self.expr(&args[0], want)?;
                let t = e.ty;
                if t == UNIT { return err(line, "값이 없는 식"); }
                mk(vec![Arg::Read(e)], t)
            }
            B::Str => { count(1, 1)?; let e = self.expr(&args[0], None)?; self.printable(&e)?; mk(vec![Arg::Read(e)], STR) }
            B::Substr => {
                count(3, 3)?;
                let mut out = vec![];
                for (a, t) in args.iter().zip([STR, I64, I64]) { let e = self.expr(a, Some(t))?; self.expect(&e, t)?; out.push(Arg::Read(e)); }
                mk(out, STR)
            }
            B::Sum => {
                count(1, 1)?;
                let e = self.expr(&args[0], None)?;
                self.seq(&e)?;
                let t = self.g.types.elem(e.ty).unwrap_or(I64);
                if t < I64 || t > F64 { return err(line, "sum은 숫자 배열에만 씀"); }
                mk(vec![Arg::Read(e)], if t == F64 || t == U64 { t } else { I64 })
            }
            B::Sqrt | B::Sin | B::Cos | B::Exp | B::Ln | B::Floor | B::Ceil | B::Pow => {
                let k = if b == B::Pow { 2 } else { 1 };
                count(k, k)?;
                let mut out = vec![];
                for a in args { let e = self.expr(a, Some(F64))?; self.expect(&e, F64)?; out.push(Arg::Read(e)); }
                mk(out, F64)
            }
            B::Abs => { count(1, 1)?; let e = self.expr(&args[0], want)?; self.num(&e)?; let t = e.ty; mk(vec![Arg::Read(e)], t) }
            B::Min | B::Max => {
                count(2, 2)?;
                let (l, r) = self.pair(&args[0], &args[1], None)?;
                self.num(&l)?;
                self.expect(&r, l.ty)?;
                let t = l.ty;
                mk(vec![Arg::Read(l), Arg::Read(r)], t)
            }
            B::Assert => {
                count(1, 2)?;
                let c = self.expr(&args[0], Some(BOOL))?;
                self.expect(&c, BOOL)?;
                let m = match args.get(1) { Some(m) => self.expr(m, Some(STR))?, None => Expr { k: K::Str("확인 실패".into()), ty: STR, line } };
                self.expect(&m, STR)?;
                mk(vec![Arg::Read(c), Arg::Read(m)], UNIT)
            }
            B::Fail | B::ReadFile | B::ParseInt | B::ParseFloat => {
                count(1, 1)?;
                let e = self.expr(&args[0], Some(STR))?;
                self.expect(&e, STR)?;
                mk(vec![Arg::Read(e)], match b { B::Fail => UNIT, B::ReadFile => STR, B::ParseInt => I64, _ => F64 })
            }
            B::WriteFile => {
                count(2, 2)?;
                let mut out = vec![];
                for a in args { let e = self.expr(a, Some(STR))?; self.expect(&e, STR)?; out.push(Arg::Read(e)); }
                mk(out, UNIT)
            }
            B::Args => { count(0, 0)?; let t = self.g.types.intern(T::Arr(STR)); mk(vec![], t) }
            B::Clock => { count(0, 0)?; mk(vec![], F64) }
            B::Input => { count(0, 0)?; mk(vec![], STR) }
            B::Hash => { count(1, 1)?; let e = self.expr(&args[0], None)?; mk(vec![Arg::Read(e)], U64) }
            B::Now => { count(0, 0)?; mk(vec![], I64) }
            B::Exists | B::Open => { count(1, 1)?; let e = self.expr(&args[0], Some(STR))?; self.expect(&e, STR)?; mk(vec![Arg::Read(e)], BOOL) }
            B::ListDir | B::TryRead | B::Env => {
                count(2, 2)?;
                let e = self.expr(&args[0], Some(STR))?;
                self.expect(&e, STR)?;
                let Ek::Mut(x) = &args[1].k else { return err(line, format!("내부 오류: {n}")) };
                let p = self.place(x)?;
                self.writable(&p, line)?;
                mk(vec![Arg::Read(e), Arg::Mut(p)], BOOL)
            }
            B::Run => {
                count(3, 3)?;
                let list = self.g.types.intern(T::Arr(STR));
                let mut out = vec![];
                for (a, t) in args.iter().zip([STR, list, STR]) { let e = self.expr(a, Some(t))?; self.expect(&e, t)?; out.push(Arg::Read(e)); }
                mk(out, BOOL)
            }
            B::Concat => err(line, "내부 오류: concat"),
        }?;
        if self.par.is_some() && b.outside() {
            return err(line, format!("par for에서는 {n}@을 쓸 수 없음. 순서가 섞임"));
        }
        if let K::Builtin(_, a) = &r.k { self.conflicts(a, line)?; }
        Ok(r)
    }
    fn seq(&self, e: &Expr) -> Res<()> {
        if self.g.types.elem(e.ty).is_some() { Ok(()) } else { err(e.line, format!("배열이나 문자열이 필요함. 받은 타입: {}", self.tn(e.ty))) }
    }
    fn num(&self, e: &Expr) -> Res<()> {
        if e.ty >= I64 && e.ty <= F64 { Ok(()) } else { err(e.line, format!("숫자가 필요함. 받은 타입: {}", self.tn(e.ty))) }
    }
}

/// In a parallel loop, an outer array written at [i] may only be read at [i] too.
fn par_reads(body: &[S], par: &ParCx, alias: &HashMap<Local, Path>, line: u32) -> Res<()> {
    let mut bad: Option<(String, u32)> = None;
    let mut f = |p: &Place, l: u32| {
        let root = alias.get(&p.base).map_or(p.base, |a| a.0);
        if let Some(w) = par.written.iter().find(|w| w.0 == root) {
            let ok = root == p.base && matches!(p.proj.first(), Some(Proj::Index(i, _)) if matches!(&i.k, K::Read(q) if q.base == par.var && q.proj.is_empty()));
            if !ok { bad = Some((w.1.clone(), l)); }
        }
    };
    walk(body, &mut f);
    match bad {
        Some((n, l)) => err(if l == 0 { line } else { l }, format!("par for에서 고치는 배열 {n}@은 자기 번호 자리만 읽을 수 있음")),
        None => Ok(()),
    }
}

/// Visit every place in a body.
pub fn walk(b: &[S], f: &mut dyn FnMut(&Place, u32)) {
    fn pl(p: &Place, l: u32, f: &mut dyn FnMut(&Place, u32)) {
        f(p, l);
        for x in &p.proj { if let Proj::Index(i, _) | Proj::Key(i, _) = x { ex(i, f); } }
    }
    fn arg(a: &Arg, l: u32, f: &mut dyn FnMut(&Place, u32)) {
        match a { Arg::Read(e) | Arg::Own(e) => ex(e, f), Arg::Mut(p) => pl(p, l, f) }
    }
    fn ex(e: &Expr, f: &mut dyn FnMut(&Place, u32)) {
        match &e.k {
            K::Read(p) => pl(p, e.line, f),
            K::Move(l) => f(&Place { base: *l, proj: vec![], ty: e.ty }, e.line),
            K::Bin(_, a, b) | K::Rep(a, b) => { ex(a, f); ex(b, f); }
            K::Un(_, a) | K::Cast(a) => ex(a, f),
            K::Struct(v) | K::Enum(_, v) | K::Arr(v) => for x in v { ex(x, f); },
            K::Call(_, a) | K::Builtin(_, a) => for x in a { arg(x, e.line, f); },
            K::Int(_) | K::Float(_) | K::Bool(_) | K::Str(_) => {}
        }
    }
    for s in b {
        match s {
            S::Let(_, e) | S::Expr(e) => ex(e, f),
            S::Assign(p, _, e, l) => { ex(e, f); pl(p, *l, f); }
            S::If(c, a, b) => { ex(c, f); walk(a, f); walk(b, f); }
            S::While(c, b) => { ex(c, f); walk(b, f); }
            S::For { lo, hi, body, .. } => { ex(lo, f); ex(hi, f); walk(body, f); }
            S::ForIn { seq, second, body, .. } => { pl(seq, 0, f); if let Some((_, p)) = second { pl(p, 0, f); } walk(body, f); }
            S::Match(p, arms) => { pl(p, 0, f); for a in arms { walk(&a.2, f); } }
            S::Return(Some(e)) => ex(e, f),
            S::Return(None) | S::Break | S::Continue => {}
            S::Block(b) => walk(b, f),
        }
    }
}

pub fn walk_calls(b: &[S], f: &mut dyn FnMut(usize)) {
    walk_exprs(b, &mut |e| if let K::Call(i, _) = &e.k { f(*i) });
}
fn place_exprs(p: &Place, f: &mut dyn FnMut(&Expr)) { for x in &p.proj { if let Proj::Index(i, _) | Proj::Key(i, _) = x { walk_expr(i, f); } } }
/// Visit an expression and every one inside it.
pub fn walk_expr(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    match &e.k {
        K::Read(p) => place_exprs(p, f),
        K::Bin(_, a, b) | K::Rep(a, b) => { walk_expr(a, f); walk_expr(b, f); }
        K::Un(_, a) | K::Cast(a) => walk_expr(a, f),
        K::Struct(v) | K::Enum(_, v) | K::Arr(v) => for x in v { walk_expr(x, f); },
        K::Call(_, a) | K::Builtin(_, a) => for x in a { match x { Arg::Read(e) | Arg::Own(e) => walk_expr(e, f), Arg::Mut(p) => place_exprs(p, f) } },
        _ => {}
    }
}
/// Visit every expression in a body.
pub fn walk_exprs(b: &[S], f: &mut dyn FnMut(&Expr)) {
    for s in b {
        match s {
            S::Let(_, e) | S::Expr(e) | S::Return(Some(e)) => walk_expr(e, f),
            S::Assign(p, _, e, _) => { walk_expr(e, f); place_exprs(p, f); }
            S::If(c, a, b) => { walk_expr(c, f); walk_exprs(a, f); walk_exprs(b, f); }
            S::While(c, b) => { walk_expr(c, f); walk_exprs(b, f); }
            S::For { lo, hi, body, .. } => { walk_expr(lo, f); walk_expr(hi, f); walk_exprs(body, f); }
            S::ForIn { seq, second, body, .. } => { place_exprs(seq, f); if let Some((_, p)) = second { place_exprs(p, f); } walk_exprs(body, f); }
            S::Match(p, arms) => { place_exprs(p, f); for a in arms { walk_exprs(&a.2, f); } }
            S::Block(b) => walk_exprs(b, f),
            _ => {}
        }
    }
}
