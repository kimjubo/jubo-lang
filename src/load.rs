//! Reading a program: the main file, the prelude and every file they `use`.
use crate::ast::*;
use crate::{check, hir, parser};

pub const PRELUDE: &str = include_str!("prelude.jubo");

pub struct Failure { pub err: Error, pub files: Vec<String>, pub text: Vec<String> }

/// `read` gets a path below the main file's folder, without the extension.
pub fn program(main: &str, name: &str, read: &mut dyn FnMut(&str) -> Result<String, String>) -> Result<hir::Program, Failure> {
    let mut files = vec![name.to_string(), "기본 함수".to_string()];
    let mut text = vec![main.to_string(), PRELUDE.to_string()];
    match go(&mut files, &mut text, read) { Ok(p) => Ok(p), Err(err) => Err(Failure { err, files, text }) }
}

fn go(files: &mut Vec<String>, text: &mut Vec<String>, read: &mut dyn FnMut(&str) -> Result<String, String>) -> Res<hir::Program> {
    let mut mods: Vec<Module> = vec![];
    let mut paths: Vec<String> = vec![String::new(), String::new()];
    while mods.len() < text.len() {
        let mut m = parser::parse(&text[mods.len()], mods.len())?;
        for (name, path, line) in &m.uses {
            let id = match paths.iter().position(|p| p == path) {
                Some(i) => i,
                None => {
                    if paths.len() >= 2000 { return err(*line, "불러온 파일이 너무 많음"); }
                    match read(path) { Ok(t) => text.push(t), Err(e) => return err(*line, e) }
                    paths.push(path.clone());
                    files.push(format!("{path}.jubo"));
                    paths.len() - 1
                }
            };
            m.links.push((name.clone(), id));
        }
        mods.push(m);
    }
    check::check(mods, files.clone())
}
