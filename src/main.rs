#![forbid(unsafe_code)]
use jubo::{ast, build, hir, interp, load};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{exit, Command};

const HELP: &str = "Jubo - 작고 빠르고 안전한 언어

쓰는 법:
  jubo run 파일.jubo [인자...]     컴파일해서 바로 실행
  jubo build 파일.jubo [-o 이름]   실행 파일 만들기
  jubo check 파일.jubo             오류만 검사
  jubo test 파일.jubo              test 블록 실행
  jubo interp 파일.jubo [인자...]  clang 없이 해석기로 실행 (느림)
  jubo ir 파일.jubo                LLVM 중간 코드 보기

build 선택: --cpu native|generic|이름   -O0..-O3";

fn die(m: impl std::fmt::Display) -> ! { eprintln!("{m}"); exit(1) }

fn load(path: &str) -> hir::Program {
    let src = match std::fs::read(path) { Ok(s) => s, Err(_) => die(format!("파일을 읽을 수 없음: {path}")) };
    let src = match String::from_utf8(src) { Ok(s) => s, Err(_) => die(format!("{path}: UTF-8 글자가 아님")) };
    let dir = Path::new(path).parent().map(PathBuf::from).unwrap_or_default();
    let mut read = |p: &str| {
        let f = dir.join(format!("{p}.jubo"));
        std::fs::read_to_string(&f).map_err(|_| format!("불러올 파일이 없거나 읽을 수 없음: {}", f.display()))
    };
    // The main file goes by its bare name so that moving a project changes nothing.
    let name = Path::new(path).file_name().map_or(path.to_string(), |n| n.to_string_lossy().into_owned());
    match load::program(&src, &name, &mut read) {
        Ok(p) => p,
        Err(load::Failure { err, files, text }) => {
            let (f, n) = ast::split_line(err.line);
            let shown = if f == 0 { path.to_string() } else { dir.join(&files[f]).display().to_string() };
            eprintln!("오류: {}\n  {shown}:{n}", err.msg);
            if let Some(l) = text[f].lines().nth(n.saturating_sub(1) as usize) { eprintln!("  | {}", l.trim_end()); }
            exit(1)
        }
    }
}
fn need_main(p: &hir::Program) -> usize { match p.main { Some(m) => m, None => die("fn main()이 없음") } }

fn clock() -> f64 {
    use std::sync::OnceLock;
    static T: OnceLock<std::time::Instant> = OnceLock::new();
    T.get_or_init(std::time::Instant::now).elapsed().as_secs_f64()
}
fn stdout_sink(b: &[u8]) { let mut o = std::io::stdout().lock(); let _ = o.write_all(b); let _ = o.flush(); }

fn interpret(p: &hir::Program, f: usize, args: Vec<String>) -> Result<(), interp::Trap> {
    let mut sink = stdout_sink;
    interp::Interp::new(p, &mut sink, args, None, 20_000, clock).run(f)
}
fn report(p: &hir::Program, t: &interp::Trap) { if t.line > 0 { eprintln!("멈춤: {} ({})", t.msg, ast::show_line(&p.files, t.line)) } else { eprintln!("멈춤: {}", t.msg) } }

fn real_main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cmd = args.first().map(String::as_str).unwrap_or("");
    let file = || match args.get(1) { Some(f) => f.clone(), None => die(HELP) };
    let o = build::Opts::default();
    match cmd {
        "run" => {
            let p = load(&file());
            need_main(&p);
            let exe = match build::cached(&p, &o) { Ok(e) => e, Err(e) => die(e) };
            match Command::new(&exe).args(&args[2..]).status() {
                Ok(s) => exit(s.code().unwrap_or(101)),
                Err(e) => die(format!("실행할 수 없음: {e}")),
            }
        }
        "build" => {
            let f = file();
            let p = load(&f);
            need_main(&p);
            let mut o = o;
            let stem = Path::new(&f).file_stem().map(PathBuf::from).unwrap_or_else(|| "a".into());
            let mut out = stem.with_extension(std::env::consts::EXE_EXTENSION);
            let mut it = args[2..].iter();
            while let Some(a) = it.next() {
                match a.as_str() {
                    "-o" => match it.next() { Some(n) => out = n.into(), None => die("-o 다음에 이름이 필요함") },
                    "--cpu" => match it.next() { Some(n) => o.cpu = n.clone(), None => die("--cpu 다음에 이름이 필요함") },
                    "-O0" | "-O1" | "-O2" | "-O3" => o.level = a[2..].into(),
                    _ => die(format!("모르는 선택: {a}")),
                }
            }
            if out.as_os_str() == f.as_str() { die("만들 파일 이름이 원본과 같음. -o로 바꿀 것"); }
            if let Err(e) = build::compile(&p, &out, &o) { die(e); }
            println!("만듦: {}", out.display());
        }
        "check" => { load(&file()); println!("이상 없음"); }
        "interp" => {
            let p = load(&file());
            let m = need_main(&p);
            if let Err(t) = interpret(&p, m, args[2..].to_vec()) { report(&p, &t); exit(101); }
        }
        "test" => {
            let p = load(&file());
            let mut bad = 0;
            for (name, f) in &p.tests {
                match interpret(&p, *f, vec![]) {
                    Ok(()) => println!("통과  {name}"),
                    Err(t) => { bad += 1; print!("실패  {name}: "); let _ = std::io::stdout().flush(); println!("{} ({})", t.msg, ast::show_line(&p.files, t.line)); }
                }
            }
            println!("{}개 중 {}개 통과", p.tests.len(), p.tests.len() - bad);
            if bad > 0 { exit(1); }
        }
        "ir" => match build::ir(&load(&file()), &o) { Ok(s) => stdout_sink(s.as_bytes()), Err(e) => die(e) },
        "--version" | "version" => println!("jubo {}{}", env!("CARGO_PKG_VERSION"), if build::have_clang() { "" } else { " (clang 없음: run과 build는 안 되고 interp만 됨)" }),
        _ => println!("{HELP}"),
    }
}

fn main() {
    // Deeply nested programs need room in the parser, checker and interpreter.
    match std::thread::Builder::new().stack_size(1 << 30).spawn(real_main) {
        Ok(h) => { if h.join().is_err() { exit(70) } }
        Err(_) => real_main(),
    }
}
