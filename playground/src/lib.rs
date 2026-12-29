//! The interpreter for a web page. JS writes source text into a buffer and calls run().
use std::cell::RefCell;
thread_local!(static BUF: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) });

#[link(wasm_import_module = "env")]
extern "C" {
    fn now() -> f64;
    fn emit(p: *const u8, n: usize);
}
fn clock() -> f64 { unsafe { now() } }
fn out(b: &[u8]) { unsafe { emit(b.as_ptr(), b.len()) } }

/// Reserve n bytes for the source and return where to write them.
#[no_mangle]
pub extern "C" fn reserve(n: usize) -> *mut u8 { BUF.with(|b| { let mut b = b.borrow_mut(); b.clear(); b.resize(n, 0); b.as_mut_ptr() }) }

/// 0 finished, 1 did not compile, 2 stopped while running. Messages go through emit().
#[no_mangle]
pub extern "C" fn run() -> i32 {
    let src = BUF.with(|b| String::from_utf8_lossy(&b.borrow()).into_owned());
    let p = match jubo::load::program(&src, "main.jubo", &mut |_| Err("실습판에서는 다른 파일을 불러올 수 없음".into())) {
        Ok(p) => p,
        Err(f) => { out(format!("{}: {}", jubo::ast::show_line(&f.files, f.err.line), f.err.msg).as_bytes()); return 1; }
    };
    let mut jobs: Vec<(Option<&str>, usize)> = p.main.iter().map(|m| (None, *m)).collect();
    if jobs.is_empty() { jobs = p.tests.iter().map(|t| (Some(t.0.as_str()), t.1)).collect(); }
    if jobs.is_empty() { out("fn main()이 없음".as_bytes()); return 1; }
    for (name, f) in jobs {
        let mut sink = |b: &[u8]| out(b);
        let mut it = jubo::interp::Interp::new(&p, &mut sink, vec![], Some(vec![]), 1000, clock);
        it.web = true;
        if let Err(t) = it.run(f) {
            out(if t.line > 0 { format!("멈춤: {} ({})", t.msg, jubo::ast::show_line(&p.files, t.line)) } else { format!("멈춤: {}", t.msg) }.as_bytes());
            return 2;
        }
        if let Some(n) = name { out(format!("통과  {n}\n").as_bytes()); }
    }
    0
}
