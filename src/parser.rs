use crate::ast::*;
use crate::lexer::*;

struct P { t: Vec<Token>, i: usize, paren: usize, no_struct: bool, depth: usize }

pub fn parse(src: &str, file: usize) -> Res<Module> {
    // Some Windows editors start a file with a byte order mark.
    let src = src.strip_prefix('\u{feff}').unwrap_or(src);
    if src.lines().count() >= 1 << FILE_SHIFT { return err(first_line(file), "파일이 너무 김"); }
    let mut p = P { t: lex(src, first_line(file))?, i: 0, paren: 0, no_struct: false, depth: 0 };
    let mut m = Module::default();
    loop {
        let line = p.line();
        match p.peek().clone() {
            Tok::Eof => return Ok(m),
            Tok::P(";") => { p.i += 1; }
            Tok::P("fn") => m.fns.push(p.func()?),
            Tok::P("use") => {
                p.i += 1;
                let mut path = vec![p.id()?];
                while p.opt(".") { path.push(p.id()?); }
                let name = path[path.len() - 1].clone();
                if m.uses.iter().any(|u| u.0 == name) { return err(line, format!("{name}@을 두 번 불러옴")); }
                m.uses.push((name, path.join("/"), line));
            }
            Tok::P("struct") => {
                p.i += 1;
                let name = p.id()?;
                let tps = p.tparams()?;
                p.eat("{")?;
                let mut fields = Vec::new();
                while !p.at("}") {
                    let n = p.id()?;
                    p.eat(":")?;
                    fields.push((n, p.ty()?));
                    p.opt(",");
                }
                p.eat("}")?;
                m.structs.push(StructE { name, tps, fields, line });
            }
            Tok::P("enum") => {
                p.i += 1;
                let name = p.id()?;
                let tps = p.tparams()?;
                p.eat("{")?;
                let mut variants = Vec::new();
                while !p.at("}") {
                    let n = p.id()?;
                    let mut tys = Vec::new();
                    if p.opt("(") {
                        while !p.at(")") { tys.push(p.ty()?); if !p.opt(",") { break; } }
                        p.eat(")")?;
                    }
                    variants.push((n, tys));
                    p.opt(",");
                }
                p.eat("}")?;
                m.enums.push(EnumE { name, tps, variants, line });
            }
            Tok::P("const") => {
                p.i += 1;
                let name = p.id()?;
                p.eat("=")?;
                let e = p.expr()?;
                m.consts.push((name, e));
            }
            Tok::P("test") => {
                p.i += 1;
                let name = match p.next() {
                    Tok::Str(parts) => match parts.as_slice() {
                        [StrPart::Lit(b)] => String::from_utf8_lossy(b).to_string(),
                        _ => return err(line, "시험 이름에는 {}를 못 씀"),
                    },
                    _ => return err(line, "test 다음에는 \"이름\"이 와야 함"),
                };
                let body = p.block()?;
                m.tests.push((name, body, line));
            }
            t => return err(line, format!("여기에는 use, fn, struct, enum, const, test만 올 수 있음. 받은 것: {}", show(&t))),
        }
    }
}

fn show(t: &Tok) -> String {
    match t {
        Tok::Int(v) => v.to_string(),
        Tok::Float(v) => v.to_string(),
        Tok::Str(_) => "문자열".into(),
        Tok::Id(s) => s.clone(),
        Tok::P(s) => s.to_string(),
        Tok::Eof => "파일 끝".into(),
    }
}

impl P {
    fn peek(&self) -> &Tok { &self.t[self.i].t }
    fn line(&self) -> u32 { self.t[self.i].line }
    fn nl(&self) -> bool { self.t[self.i].nl && self.paren == 0 }
    fn next(&mut self) -> Tok {
        let t = self.t[self.i].t.clone();
        if self.i + 1 < self.t.len() { self.i += 1; }
        t
    }
    fn at(&self, s: &str) -> bool { matches!(self.peek(), Tok::P(p) if *p == s) }
    fn opt(&mut self, s: &str) -> bool { if self.at(s) { self.i += 1; true } else { false } }
    fn eat(&mut self, s: &str) -> Res<()> {
        if self.opt(s) { Ok(()) } else { err(self.line(), format!("'{}'가 필요함. 받은 것: {}", s, show(self.peek()))) }
    }
    fn id(&mut self) -> Res<String> {
        let line = self.line();
        match self.next() {
            Tok::Id(s) => Ok(s),
            t => err(line, format!("이름이 필요함. 받은 것: {}", show(&t))),
        }
    }
    fn enter(&mut self) -> Res<()> {
        self.depth += 1;
        if self.depth > 200 { return err(self.line(), "식이나 블록이 너무 깊게 겹침 (최대 200)"); }
        Ok(())
    }
    fn ty(&mut self) -> Res<TyE> {
        if self.opt("[") {
            self.enter()?;
            let t = self.ty()?;
            self.depth -= 1;
            self.eat("]")?;
            Ok(TyE::Arr(Box::new(t)))
        } else {
            let mut name = self.id()?;
            let mut module = None;
            if self.opt(".") { module = Some(std::mem::replace(&mut name, self.id()?)); }
            let mut args = vec![];
            if self.opt("<") {
                self.enter()?;
                loop { args.push(self.ty()?); if !self.opt(",") { break; } }
                self.depth -= 1;
                self.close_angle()?;
            }
            Ok(TyE::Name(module, name, args))
        }
    }
    /// Eat one ">", splitting tokens such as ">>" and ">=".
    fn close_angle(&mut self) -> Res<()> {
        let rest = match self.peek() { Tok::P(">>") => ">", Tok::P(">=") => "=", Tok::P(">>=") => ">=", _ => return self.eat(">") };
        self.t[self.i].t = Tok::P(rest);
        Ok(())
    }
    fn tparams(&mut self) -> Res<Vec<String>> {
        let mut v = vec![];
        if self.opt("<") {
            loop {
                let line = self.line();
                let n = self.id()?;
                if v.contains(&n) { return err(line, format!("타입 인자 이름이 겹침: {n}")); }
                v.push(n);
                if !self.opt(",") { break; }
            }
            self.close_angle()?;
        }
        Ok(v)
    }
    fn func(&mut self) -> Res<FnE> {
        let line = self.line();
        self.eat("fn")?;
        let name = self.id()?;
        let tps = self.tparams()?;
        self.eat("(")?;
        let mut params = Vec::new();
        while !self.at(")") {
            let line = self.line();
            let mode = if self.opt("mut") { Mode::Mut } else if self.opt("own") { Mode::Own } else { Mode::Read };
            let name = self.id()?;
            self.eat(":")?;
            params.push(ParamE { name, mode, ty: self.ty()?, line });
            if !self.opt(",") { break; }
        }
        self.eat(")")?;
        let ret = if self.opt("->") { Some(self.ty()?) } else { None };
        let body = self.block()?;
        Ok(FnE { name, tps, params, ret, body, line })
    }
    fn block(&mut self) -> Res<Vec<St>> {
        self.enter()?;
        self.eat("{")?;
        let (sp, sn) = (std::mem::take(&mut self.paren), std::mem::take(&mut self.no_struct));
        let mut v = Vec::new();
        loop {
            while self.opt(";") {}
            if self.at("}") { break; }
            if *self.peek() == Tok::Eof { return err(self.line(), "'}'가 부족함"); }
            v.push(self.stmt()?);
            if !self.at("}") && !self.at(";") && !self.nl() {
                return err(self.line(), format!("문장이 끝나야 하는 자리. 받은 것: {}", show(self.peek())));
            }
        }
        self.eat("}")?;
        self.paren = sp;
        self.no_struct = sn;
        self.depth -= 1;
        Ok(v)
    }
    fn cond(&mut self) -> Res<Ex> {
        let s = std::mem::replace(&mut self.no_struct, true);
        let e = self.expr()?;
        self.no_struct = s;
        Ok(e)
    }
    fn stmt(&mut self) -> Res<St> {
        let line = self.line();
        let k = match self.peek().clone() {
            Tok::P(w @ ("let" | "var")) => {
                self.i += 1;
                let name = self.id()?;
                let ty = if self.opt(":") { Some(self.ty()?) } else { None };
                self.eat("=")?;
                Sk::Let { name, mutable: w == "var", ty, init: self.expr()? }
            }
            Tok::P("if") => self.if_stmt()?,
            Tok::P("while") => { self.i += 1; let c = self.cond()?; Sk::While(c, self.block()?) }
            Tok::P(w @ ("for" | "par")) => {
                self.i += 1;
                if w == "par" { self.eat("for")?; }
                let mut var = self.id()?;
                let mut idx = None;
                if self.opt(",") { idx = Some(std::mem::replace(&mut var, self.id()?)); }
                self.eat("in")?;
                let lo = self.cond()?;
                if self.opt("..") {
                    if idx.is_some() { return err(line, "범위를 돌 때는 변수를 하나만 씀"); }
                    let hi = self.cond()?;
                    Sk::ForRange { var, lo, hi, body: self.block()?, par: w == "par" }
                } else if w == "par" {
                    return err(line, "par for는 a..b 범위만 됨");
                } else {
                    Sk::ForIn { idx, var, seq: lo, body: self.block()? }
                }
            }
            Tok::P("match") => {
                self.i += 1;
                let e = self.cond()?;
                self.eat("{")?;
                let mut arms = Vec::new();
                while !self.at("}") {
                    let line = self.line();
                    let (variant, mut binds) = if self.opt("else") { (None, vec![]) } else { (Some(self.id()?), vec![]) };
                    if variant.is_some() && self.opt("(") {
                        while !self.at(")") { binds.push(self.id()?); if !self.opt(",") { break; } }
                        self.eat(")")?;
                    }
                    self.eat("=>")?;
                    let body = if self.at("{") { self.block()? } else { vec![self.stmt()?] };
                    arms.push(Arm { line, variant, binds, body });
                    self.opt(",");
                }
                self.eat("}")?;
                Sk::Match(e, arms)
            }
            Tok::P("return") => {
                self.i += 1;
                if self.at("}") || self.at(";") || self.nl() { Sk::Return(None) } else { Sk::Return(Some(self.expr()?)) }
            }
            Tok::P("break") => { self.i += 1; Sk::Break }
            Tok::P("continue") => { self.i += 1; Sk::Continue }
            Tok::P("{") => Sk::Block(self.block()?),
            _ => {
                let e = self.expr()?;
                let op = match self.peek() {
                    Tok::P("=") => Some(None),
                    Tok::P("+=") => Some(Some(BinOp::Add)), Tok::P("-=") => Some(Some(BinOp::Sub)),
                    Tok::P("*=") => Some(Some(BinOp::Mul)), Tok::P("/=") => Some(Some(BinOp::Div)),
                    Tok::P("%=") => Some(Some(BinOp::Rem)), Tok::P("&=") => Some(Some(BinOp::And)),
                    Tok::P("|=") => Some(Some(BinOp::Or)), Tok::P("^=") => Some(Some(BinOp::Xor)),
                    Tok::P("<<=") => Some(Some(BinOp::Shl)), Tok::P(">>=") => Some(Some(BinOp::Shr)),
                    Tok::P("+%=") => Some(Some(BinOp::AddW)), Tok::P("-%=") => Some(Some(BinOp::SubW)),
                    Tok::P("*%=") => Some(Some(BinOp::MulW)),
                    _ => None,
                };
                match op {
                    Some(op) => { self.i += 1; Sk::Assign { place: e, op, val: self.expr()? } }
                    None => Sk::Expr(e),
                }
            }
        };
        Ok(St { k, line })
    }
    fn if_stmt(&mut self) -> Res<Sk> {
        self.eat("if")?;
        let c = self.cond()?;
        let a = self.block()?;
        let mut b = vec![];
        if self.opt("else") {
            let line = self.line();
            if self.at("if") {
                self.enter()?;
                b.push(St { k: self.if_stmt()?, line });
                self.depth -= 1;
            } else { b = self.block()?; }
        }
        Ok(Sk::If(c, a, b))
    }
    pub fn expr(&mut self) -> Res<Ex> {
        self.enter()?;
        let e = self.bin(0)?;
        self.depth -= 1;
        Ok(e)
    }
    fn bin(&mut self, min: u8) -> Res<Ex> {
        let mut l = self.unary()?;
        loop {
            if self.nl() { return Ok(l); }
            let line = self.line();
            let Tok::P(s) = *self.peek() else { return Ok(l) };
            use BinOp::*;
            let (op, prec) = match s {
                "||" => (LOr, 1), "&&" => (LAnd, 2),
                "==" => (Eq, 3), "!=" => (Ne, 3), "<" => (Lt, 3), "<=" => (Le, 3), ">" => (Gt, 3), ">=" => (Ge, 3),
                "|" => (Or, 4), "^" => (Xor, 5), "&" => (And, 6),
                "<<" => (Shl, 7), ">>" => (Shr, 7),
                "+" => (Add, 8), "-" => (Sub, 8), "+%" => (AddW, 8), "-%" => (SubW, 8),
                "*" => (Mul, 9), "/" => (Div, 9), "%" => (Rem, 9), "*%" => (MulW, 9),
                "as" => {
                    self.i += 1;
                    let t = self.ty()?;
                    l = Ex { k: Ek::Cast(Box::new(l), t), line };
                    continue;
                }
                _ => return Ok(l),
            };
            if prec < min { return Ok(l); }
            if prec == 3 && min == 4 { return Ok(l); }
            self.i += 1;
            self.enter()?;
            let r = self.bin(prec + 1)?;
            self.depth -= 1;
            if prec == 3 {
                if let Tok::P("==" | "!=" | "<" | "<=" | ">" | ">=") = self.peek() {
                    if !self.nl() { return err(self.line(), "비교는 이어 쓸 수 없음. &&로 나눠 쓸 것"); }
                }
            }
            l = Ex { k: Ek::Bin(op, Box::new(l), Box::new(r)), line };
        }
    }
    fn unary(&mut self) -> Res<Ex> {
        let line = self.line();
        let op = match self.peek() {
            Tok::P("-") => UnOp::Neg, Tok::P("!") => UnOp::Not, Tok::P("~") => UnOp::BitNot,
            _ => return self.postfix(),
        };
        self.i += 1;
        self.enter()?;
        let e = self.unary()?;
        self.depth -= 1;
        // Fold negative literals so that the smallest integer can be written.
        Ok(match (op, &e.k) {
            (UnOp::Neg, Ek::Int(v)) => Ex { k: Ek::Int(-v), line },
            (UnOp::Neg, Ek::Float(v)) => Ex { k: Ek::Float(-v), line },
            _ => Ex { k: Ek::Un(op, Box::new(e)), line },
        })
    }
    fn args(&mut self) -> Res<Vec<Ex>> {
        // After "(".
        self.paren += 1;
        let s = std::mem::take(&mut self.no_struct);
        let mut v = Vec::new();
        while !self.at(")") {
            let line = self.line();
            if self.opt("mut") {
                let e = self.expr()?;
                v.push(Ex { k: Ek::Mut(Box::new(e)), line });
            } else { v.push(self.expr()?); }
            if !self.opt(",") { break; }
        }
        self.paren -= 1;
        self.no_struct = s;
        self.eat(")")?;
        Ok(v)
    }
    fn postfix(&mut self) -> Res<Ex> {
        let mut e = self.atom()?;
        loop {
            let line = self.line();
            if self.at("[") && !self.nl() {
                self.i += 1;
                self.paren += 1;
                let s = std::mem::take(&mut self.no_struct);
                let ix = self.expr()?;
                self.no_struct = s;
                self.paren -= 1;
                self.eat("]")?;
                e = Ex { k: Ek::Index(Box::new(e), Box::new(ix)), line };
            } else if self.opt(".") {
                let n = self.id()?;
                if self.at("(") && !self.nl() {
                    self.i += 1;
                    let a = self.args()?;
                    e = Ex { k: Ek::MCall(Box::new(e), n, a), line };
                } else if let (true, Ek::Name(m)) = (self.at("{") && !self.no_struct && !self.nl() && upper(&n), &e.k) {
                    let m = m.clone();
                    e = Ex { k: Ek::Struct(Some(m), n, self.fields()?), line };
                } else {
                    e = Ex { k: Ek::Field(Box::new(e), n), line };
                }
            } else { return Ok(e); }
        }
    }
    /// `{ name: value, ... }`
    fn fields(&mut self) -> Res<Vec<(String, Ex)>> {
        self.eat("{")?;
        self.paren += 1;
        let mut f = Vec::new();
        while !self.at("}") {
            let k = self.id()?;
            self.eat(":")?;
            f.push((k, self.expr()?));
            if !self.opt(",") { break; }
        }
        self.paren -= 1;
        self.eat("}")?;
        Ok(f)
    }
    fn atom(&mut self) -> Res<Ex> {
        let line = self.line();
        let k = match self.next() {
            Tok::Int(v) => Ek::Int(v),
            Tok::Float(v) => Ek::Float(v),
            Tok::P("true") => Ek::Bool(true),
            Tok::P("false") => Ek::Bool(false),
            Tok::Str(parts) => {
                if let [StrPart::Lit(b)] = parts.as_slice() { Ek::Str(b.clone()) } else {
                    let mut v = Vec::new();
                    for p in parts {
                        v.push(match p {
                            StrPart::Lit(b) => Ex { k: Ek::Str(b), line },
                            StrPart::Code(s, l) => {
                                let mut q = P { t: lex(&s, l)?, i: 0, paren: 1, no_struct: false, depth: self.depth };
                                let e = q.expr()?;
                                if *q.peek() != Tok::Eof { return err(l, format!("문자열 안의 {{}} 식이 잘못됨: {s}")); }
                                e
                            }
                        });
                    }
                    Ek::Interp(v)
                }
            }
            Tok::P("(") => {
                self.paren += 1;
                let s = std::mem::take(&mut self.no_struct);
                let e = self.expr()?;
                self.no_struct = s;
                self.paren -= 1;
                self.eat(")")?;
                return Ok(e);
            }
            Tok::P("[") => {
                self.paren += 1;
                let s = std::mem::take(&mut self.no_struct);
                let mut v = Vec::new();
                let mut rep = None;
                while !self.at("]") {
                    v.push(self.expr()?);
                    if v.len() == 1 && self.opt(";") { rep = Some(self.expr()?); break; }
                    if !self.opt(",") { break; }
                }
                self.no_struct = s;
                self.paren -= 1;
                self.eat("]")?;
                match rep { Some(n) => Ek::Rep(Box::new(v.remove(0)), Box::new(n)), None => Ek::Arr(v) }
            }
            Tok::Id(n) => {
                if self.at("(") && !self.nl() {
                    self.i += 1;
                    Ek::Call(n, self.args()?)
                } else if self.at("{") && !self.no_struct && !self.nl()
                    && upper(&n) {
                    Ek::Struct(None, n, self.fields()?)
                } else { Ek::Name(n) }
            }
            Tok::P("mut") => return err(line, "mut는 함수에 넘기는 값 앞에만 씀"),
            t => return err(line, format!("식이 필요함. 받은 것: {}", show(&t))),
        };
        Ok(Ex { k, line })
    }
}

fn upper(n: &str) -> bool { n.chars().next().map_or(false, |c| c.is_uppercase()) }
