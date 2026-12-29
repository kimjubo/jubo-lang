//! Jubo: a small language with value semantics, compiled through LLVM.
#![forbid(unsafe_code)]
pub mod ast;
pub mod build;
pub mod check;
pub mod hir;
pub mod host;
pub mod interp;
pub mod lexer;
pub mod load;
pub mod llvm;
pub mod loops;
pub mod parser;
