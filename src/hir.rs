//! Typed, checked program. Both back ends (interpreter and LLVM) read this.
use crate::ast::{BinOp, Mode, UnOp};

pub type Ty = usize; // index into Types::list
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum T { Unit, Bool, Int { bits: u8, signed: bool }, F64, Str, Arr(Ty), Struct(usize), Enum(usize) }

pub const UNIT: Ty = 0;
pub const BOOL: Ty = 1;
pub const I64: Ty = 2;
pub const I32: Ty = 3;
pub const U8: Ty = 4;
pub const U32: Ty = 5;
pub const U64: Ty = 6;
pub const F64: Ty = 7;
pub const STR: Ty = 8;

#[derive(Debug, Clone)]
pub struct StructD {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
    /// Module and position of the declaration, and what its type parameters became.
    pub origin: (usize, usize),
    pub args: Vec<Ty>,
}
#[derive(Debug, Clone)]
pub struct EnumD {
    pub name: String,
    pub variants: Vec<(String, Vec<Ty>)>,
    /// Contains itself, so a value is one pointer to a heap cell (or a small number for
    /// variants with no payload).
    pub heap: bool,
    pub origin: (usize, usize),
    pub args: Vec<Ty>,
}

#[derive(Debug, Clone, Default)]
pub struct Types { pub list: Vec<T>, pub structs: Vec<StructD>, pub enums: Vec<EnumD> }

impl Types {
    pub fn new() -> Self {
        let i = |bits, signed| T::Int { bits, signed };
        Types { list: vec![T::Unit, T::Bool, i(64, true), i(32, true), i(8, false), i(32, false), i(64, false), T::F64, T::Str], structs: vec![], enums: vec![] }
    }
    pub fn intern(&mut self, t: T) -> Ty {
        if let Some(i) = self.list.iter().position(|x| *x == t) { return i; }
        self.list.push(t);
        self.list.len() - 1
    }
    pub fn int(&self, t: Ty) -> Option<(u8, bool)> {
        if let T::Int { bits, signed } = self.list[t] { Some((bits, signed)) } else { None }
    }
    pub fn elem(&self, t: Ty) -> Option<Ty> {
        match self.list[t] { T::Arr(e) => Some(e), T::Str => Some(U8), _ => None }
    }
    pub fn scalar(&self, t: Ty) -> bool { t <= F64 }
    /// Copy types hold no heap memory.
    pub fn copy(&self, t: Ty) -> bool {
        match &self.list[t] {
            T::Str | T::Arr(_) => false,
            T::Struct(s) => self.structs[*s].fields.iter().all(|f| self.copy(f.1)),
            T::Enum(e) => { let e = &self.enums[*e]; !e.heap && e.variants.iter().all(|v| v.1.iter().all(|t| self.copy(*t))) }
            _ => true,
        }
    }
    pub fn name(&self, t: Ty) -> String {
        match &self.list[t] {
            T::Unit => "()".into(), T::Bool => "bool".into(), T::F64 => "f64".into(), T::Str => "str".into(),
            T::Int { bits, signed } => format!("{}{}", if *signed { 'i' } else { 'u' }, bits),
            T::Arr(e) => format!("[{}]", self.name(*e)),
            T::Struct(s) => self.structs[*s].name.clone(),
            T::Enum(e) => self.enums[*e].name.clone(),
        }
    }
}

pub fn int_range(bits: u8, signed: bool) -> (i128, i128) {
    if signed { (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1) } else { (0, (1i128 << bits) - 1) }
}

pub type Local = usize;

#[derive(Debug, Clone)]
pub enum Proj {
    Field(usize),
    Index(Box<Expr>, u32),
    /// A map entry. The expression is a call of the map's find function with the key as its
    /// only argument; the map itself is the place so far.
    Key(Box<Expr>, u32),
}
#[derive(Debug, Clone)]
pub struct Place { pub base: Local, pub proj: Vec<Proj>, pub ty: Ty }

#[derive(Debug, Clone)]
pub struct Expr { pub k: K, pub ty: Ty, pub line: u32 }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum B {
    /// Print pieces with no separators.
    Write,
    Len, Push, Pop, Clear, Clone, Str, Concat, Append, Substr, Swap, Sum,
    Sqrt, Sin, Cos, Exp, Ln, Pow, Floor, Ceil, Abs, Min, Max,
    Assert, Fail, ReadFile, WriteFile, Args, Clock, Input, ParseInt, ParseFloat, Truncate, Hash,
    /// Used by the prelude only. The ones that fetch something fill a place and return whether it worked.
    ListDir, Exists, TryRead, Env, Now, Run, Open,
}
impl B {
    /// Prints, or touches files or other programs. Not allowed in parallel loops.
    pub fn outside(self) -> bool {
        matches!(self, B::Write | B::ReadFile | B::WriteFile | B::Input | B::ListDir | B::Exists | B::TryRead | B::Run | B::Open)
    }
}

#[derive(Debug, Clone)]
pub enum K {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(Vec<u8>),
    /// Read a place. Scalars load; aggregates act as a borrowed reference.
    Read(Place),
    /// Take the whole variable; it becomes empty.
    Move(Local),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    Un(UnOp, Box<Expr>),
    Cast(Box<Expr>),
    Call(usize, Vec<Arg>),
    Builtin(B, Vec<Arg>),
    Struct(Vec<Expr>),
    Enum(usize, Vec<Expr>),
    Arr(Vec<Expr>),
    Rep(Box<Expr>, Box<Expr>),
}
#[derive(Debug, Clone)]
pub enum Arg { Read(Expr), Mut(Place), Own(Expr) }

#[derive(Debug, Clone)]
pub enum S {
    Let(Local, Expr),
    Assign(Place, Option<BinOp>, Expr, u32),
    Expr(Expr),
    If(Expr, Vec<S>, Vec<S>),
    While(Expr, Vec<S>),
    For { var: Local, lo: Expr, hi: Expr, body: Vec<S>, par: bool },
    /// `idx` counts from 0; `second` walks another array of the same length (a map's values).
    ForIn { idx: Option<Local>, var: Local, seq: Place, second: Option<(Local, Place)>, body: Vec<S> },
    /// Arms: variant index (None = else), payload locals, body.
    Match(Place, Vec<(Option<usize>, Vec<Local>, Vec<S>)>),
    Return(Option<Expr>),
    Break,
    Continue,
    Block(Vec<S>),
}

#[derive(Debug, Clone)]
pub struct LocalD { pub name: String, pub ty: Ty, /** Refers into another place; owns nothing. */ pub alias: bool }

#[derive(Debug, Clone)]
pub struct Func {
    pub name: String,
    pub params: Vec<(Local, Mode, Ty)>,
    pub ret: Ty,
    pub locals: Vec<LocalD>,
    pub body: Vec<S>,
    pub line: u32,
}
#[derive(Debug, Clone)]
pub struct Program { pub files: Vec<String>, pub types: Types, pub fns: Vec<Func>, pub main: Option<usize>, pub tests: Vec<(String, usize)> }
