//! Syntax tree produced by the parser.

#[derive(Debug, Clone)]
pub struct Error {
    pub line: u32,
    pub msg: String,
}
pub type Res<T> = Result<T, Error>;
pub fn err<T>(line: u32, msg: impl Into<String>) -> Res<T> {
    Err(Error { line, msg: josa(&msg.into()) })
}

/// Pick the Korean particle that fits the word before it ("@은", "@을", "@이").
fn josa(m: &str) -> String {
    let mut out = String::new();
    let mut it = m.chars().peekable();
    while let Some(c) = it.next() {
        let pair = match (c, it.peek()) { ('@', Some('은')) => ('은', '는'), ('@', Some('을')) => ('을', '를'), ('@', Some('이')) => ('이', '가'), _ => { out.push(c); continue; } };
        it.next();
        let closed = match out.chars().last() {
            Some(h @ '가'..='힣') => (h as u32 - '가' as u32) % 28 != 0,
            Some(l) => "013678lmnrLMNR".contains(l),
            None => false,
        };
        out.push(if closed { pair.0 } else { pair.1 });
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add, Sub, Mul, Div, Rem,
    AddW, SubW, MulW,
    And, Or, Xor, Shl, Shr,
    Eq, Ne, Lt, Le, Gt, Ge,
    LAnd, LOr,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp { Neg, Not, BitNot }

#[derive(Debug, Clone)]
pub enum TyE { /** module, name, type arguments */ Name(Option<String>, String, Vec<TyE>), Arr(Box<TyE>) }

#[derive(Debug, Clone)]
pub struct Ex { pub k: Ek, pub line: u32 }

#[derive(Debug, Clone)]
pub enum Ek {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(Vec<u8>),
    Interp(Vec<Ex>),
    Name(String),
    Bin(BinOp, Box<Ex>, Box<Ex>),
    Un(UnOp, Box<Ex>),
    Cast(Box<Ex>, TyE),
    Call(String, Vec<Ex>),
    MCall(Box<Ex>, String, Vec<Ex>),
    Mut(Box<Ex>),
    Index(Box<Ex>, Box<Ex>),
    Field(Box<Ex>, String),
    Arr(Vec<Ex>),
    Rep(Box<Ex>, Box<Ex>),
    Struct(Option<String>, String, Vec<(String, Ex)>),
}

#[derive(Debug, Clone)]
pub struct Arm {
    pub line: u32,
    /// None is `else`.
    pub variant: Option<String>,
    pub binds: Vec<String>,
    pub body: Vec<St>,
}

#[derive(Debug, Clone)]
pub struct St { pub k: Sk, pub line: u32 }

#[derive(Debug, Clone)]
pub enum Sk {
    Let { name: String, mutable: bool, ty: Option<TyE>, init: Ex },
    Assign { place: Ex, op: Option<BinOp>, val: Ex },
    Expr(Ex),
    If(Ex, Vec<St>, Vec<St>),
    While(Ex, Vec<St>),
    ForRange { var: String, lo: Ex, hi: Ex, body: Vec<St>, par: bool },
    ForIn { idx: Option<String>, var: String, seq: Ex, body: Vec<St> },
    Match(Ex, Vec<Arm>),
    Return(Option<Ex>),
    Break,
    Continue,
    Block(Vec<St>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Mode { Read, Mut, Own }

#[derive(Debug, Clone)]
pub struct ParamE { pub name: String, pub mode: Mode, pub ty: TyE, pub line: u32 }

#[derive(Debug, Clone)]
pub struct FnE {
    pub name: String,
    pub tps: Vec<String>,
    pub params: Vec<ParamE>,
    pub ret: Option<TyE>,
    pub body: Vec<St>,
    pub line: u32,
}
#[derive(Debug, Clone)]
pub struct StructE { pub name: String, pub tps: Vec<String>, pub fields: Vec<(String, TyE)>, pub line: u32 }
#[derive(Debug, Clone)]
pub struct EnumE { pub name: String, pub tps: Vec<String>, pub variants: Vec<(String, Vec<TyE>)>, pub line: u32 }

#[derive(Debug, Clone, Default)]
pub struct Module {
    /// Name used in code, path below the main file's folder, line.
    pub uses: Vec<(String, String, u32)>,
    /// Filled in by the loader: name used in code, module number.
    pub links: Vec<(String, usize)>,
    pub fns: Vec<FnE>,
    pub structs: Vec<StructE>,
    pub enums: Vec<EnumE>,
    pub consts: Vec<(String, Ex)>,
    pub tests: Vec<(String, Vec<St>, u32)>,
}

/// Lines carry their file: file number in the upper bits, line in the lower 20.
pub const FILE_SHIFT: u32 = 20;
pub fn first_line(file: usize) -> u32 { ((file as u32) << FILE_SHIFT) | 1 }
pub fn split_line(l: u32) -> (usize, u32) { ((l >> FILE_SHIFT) as usize, l & ((1 << FILE_SHIFT) - 1)) }
/// "5번째 줄", with the file name when it is not the main file.
pub fn show_line(files: &[String], l: u32) -> String {
    let (f, n) = split_line(l);
    match files.get(f) { Some(name) if f > 0 => format!("{name} {n}번째 줄"), _ => format!("{n}번째 줄") }
}
