//! Turning a checked program into an executable with clang.
use crate::hir::Program;
use crate::llvm;
use std::path::{Path, PathBuf};
use std::process::Command;

const RUNTIME: &str = include_str!("runtime.c");

pub fn hash(parts: &[&[u8]]) -> String {
    // FNV-1a, twice with different seeds: only names cache entries.
    let mut a = 0xcbf29ce484222325u64;
    let mut b = 0x9e3779b97f4a7c15u64;
    for p in parts {
        for c in p.iter().chain(&[0xff]) {
            a = (a ^ *c as u64).wrapping_mul(0x100000001b3);
            b = (b ^ *c as u64).wrapping_mul(0x100000001b3).rotate_left(23);
        }
    }
    format!("{a:016x}{b:016x}")
}

fn cache_dir() -> PathBuf {
    if let Some(d) = std::env::var_os("JUBO_CACHE") { return d.into(); }
    let base = std::env::var_os("LOCALAPPDATA").map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))
        .unwrap_or_else(std::env::temp_dir);
    base.join("jubo")
}

pub fn clang() -> String { std::env::var("JUBO_CLANG").unwrap_or_else(|_| "clang".into()) }

pub fn have_clang() -> bool { Command::new(clang()).arg("--version").output().map_or(false, |o| o.status.success()) }

fn run(c: &mut Command) -> Result<Vec<u8>, String> {
    let o = c.output().map_err(|_| "clang을 실행할 수 없음. LLVM(clang 16 이상)을 설치할 것".to_string())?;
    if o.status.success() { Ok(o.stdout) } else { Err(format!("clang 실패:\n{}", String::from_utf8_lossy(&o.stderr))) }
}

pub struct Opts { pub cpu: String, pub level: String }
impl Default for Opts { fn default() -> Self { Opts { cpu: "native".into(), level: "3".into() } } }

fn cpu_flag(o: &Opts) -> Vec<String> {
    if o.cpu == "generic" { vec![] } else if cfg!(target_arch = "aarch64") { vec![format!("-mcpu={}", o.cpu)] } else { vec![format!("-march={}", o.cpu)] }
}

/// Compiled runtime and target description, made once per clang and CPU.
fn support(o: &Opts) -> Result<(PathBuf, String), String> {
    let plain = std::env::var_os("JUBO_ASAN").is_some();
    let ver = run(Command::new(clang()).arg("--version"))?;
    let dir = cache_dir().join(format!("rt-{}", hash(&[RUNTIME.as_bytes(), &ver, o.cpu.as_bytes(), &[plain as u8]])));
    let (obj, tgt) = (dir.join("rt.o"), dir.join("target.txt"));
    if let (true, Ok(t)) = (obj.exists(), std::fs::read_to_string(&tgt)) { return Ok((obj, t)); }
    std::fs::create_dir_all(&dir).map_err(|e| format!("캐시 폴더를 만들 수 없음: {e}"))?;
    let tag = std::process::id();
    let src = dir.join(format!("rt-{tag}.c"));
    let tmp = dir.join(format!("rt-{tag}.o"));
    std::fs::write(&src, RUNTIME).map_err(|e| e.to_string())?;
    let ll = run(Command::new(clang()).args(["-x", "c", "-S", "-emit-llvm", "-O0", "-o", "-"]).arg(&src))?;
    let t: String = String::from_utf8_lossy(&ll).lines().filter(|l| l.starts_with("target ")).map(|l| format!("{l}\n")).collect();
    run(Command::new(clang()).args(["-O3", "-ffp-contract=off", "-c"]).args(cpu_flag(o)).args(plain.then_some("-DJUBO_PLAIN_ALLOC")).arg(&src).arg("-o").arg(&tmp))?;
    std::fs::rename(&tmp, &obj).map_err(|e| e.to_string())?;
    std::fs::write(&tgt, &t).map_err(|e| e.to_string())?;
    let _ = std::fs::remove_file(&src);
    Ok((obj, t))
}

pub fn ir(p: &Program, o: &Opts) -> Result<String, String> { Ok(llvm::generate(p, &support(o)?.1, false)) }

pub fn compile(p: &Program, out: &Path, o: &Opts) -> Result<(), String> {
    let (rt, target) = support(o)?;
    let asan = std::env::var_os("JUBO_ASAN").is_some();
    let mut text = llvm::generate(p, &target, asan);
    if asan { text = text.replace(" nounwind {", " nounwind sanitize_address {"); }
    let mut ll = out.as_os_str().to_owned();
    ll.push(format!(".{}.ll", std::process::id()));
    let ll = PathBuf::from(ll);
    std::fs::write(&ll, text).map_err(|e| format!("쓸 수 없음: {}: {e}", ll.display()))?;
    let mut c = Command::new(clang());
    c.arg(format!("-O{}", o.level)).args(cpu_flag(o)).arg("-Wno-override-module").arg(&ll).arg(&rt).arg("-o").arg(out);
    if asan { c.arg("-fsanitize=address"); }
    // The target, not this machine, decides: JUBO_CLANG may be a cross compiler.
    c.args(if target.contains("windows") { ["-lshell32", "-lole32"] } else { ["-lm", "-lpthread"] });
    let r = run(&mut c);
    let _ = std::fs::remove_file(&ll);
    r.map(|_| ())
}

/// Executable for `run`, reused while the program stays the same.
pub fn cached(p: &Program, o: &Opts) -> Result<PathBuf, String> {
    let (_, target) = support(o)?;
    let text = llvm::generate(p, &target, false);
    let dir = cache_dir().join("bin");
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let exe = dir.join(format!("{}{}", hash(&[text.as_bytes(), RUNTIME.as_bytes(), o.cpu.as_bytes(), o.level.as_bytes()]), std::env::consts::EXE_SUFFIX));
    if !exe.exists() {
        let tmp = dir.join(format!("tmp-{}{}", std::process::id(), std::env::consts::EXE_SUFFIX));
        compile(p, &tmp, o)?;
        std::fs::rename(&tmp, &exe).map_err(|e| e.to_string())?;
    }
    Ok(exe)
}
