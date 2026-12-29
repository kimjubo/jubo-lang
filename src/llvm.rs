//! LLVM IR generation. Relies on what check.rs proved: one owner per value, no overlap
//! between a changed place and anything read at the same time.
use crate::ast::{BinOp, Mode, UnOp};
use crate::check::walk;
use crate::hir::*;
use crate::loops::{plan, Plan};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
use std::rc::Rc;

macro_rules! w { ($d:expr, $($a:tt)*) => {{ let _ = writeln!($d, $($a)*); }} }

const DECLS: &str = r#"
%vec = type { ptr, i64, i64 }
declare noalias ptr @malloc(i64) nounwind allockind("alloc,uninitialized") allocsize(0) memory(inaccessiblemem: readwrite) "alloc-family"="malloc"
declare void @free(ptr nocapture allocptr) nounwind allockind("free") memory(argmem: readwrite, inaccessiblemem: readwrite) "alloc-family"="malloc"
declare i32 @memcmp(ptr nocapture readonly, ptr nocapture readonly, i64) nounwind memory(argmem: read)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias nocapture writeonly, ptr noalias nocapture readonly, i64, i1 immarg)
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg)
declare void @llvm.assume(i1)
declare i64 @llvm.umax.i64(i64, i64)
declare double @llvm.sqrt.f64(double)
declare double @llvm.sin.f64(double)
declare double @llvm.cos.f64(double)
declare double @llvm.exp.f64(double)
declare double @llvm.log.f64(double)
declare double @llvm.pow.f64(double, double)
declare double @llvm.floor.f64(double)
declare double @llvm.ceil.f64(double)
declare double @llvm.fabs.f64(double)
declare double @llvm.trunc.f64(double)
declare {i64, i1} @llvm.umul.with.overflow.i64.x(i64, i64)
declare void @jubo_trap_overflow(i32) cold noreturn nounwind
declare void @jubo_trap_div0(i32) cold noreturn nounwind
declare void @jubo_trap_index(i64, i64, i32, i32) cold noreturn nounwind
declare void @jubo_trap_shift(i64, i32, i32, i32) cold noreturn nounwind
declare void @jubo_trap_cast(i64, i32, ptr, i32) cold noreturn nounwind
declare void @jubo_trap_len(i64, i32) cold noreturn nounwind
declare void @jubo_trap_pop(i32) cold noreturn nounwind
declare void @jubo_trap_substr(i64, i64, i64, i32) cold noreturn nounwind
declare void @jubo_trap_msg(ptr, i64, i32) cold noreturn nounwind
declare void @jubo_trap_key(i32) cold noreturn nounwind
declare void @jubo_trap_oom() cold noreturn nounwind
declare noalias ptr @jubo_zeroed(i64) nounwind
declare void @jubo_grow(ptr nocapture, i64, i64) cold nounwind
declare i64 @jubo_fmt_i64(ptr nocapture, i64) nounwind
declare i64 @jubo_fmt_u64(ptr nocapture, i64) nounwind
declare i64 @jubo_fmt_bool(ptr nocapture, i32) nounwind
declare i64 @jubo_fmt_f64(ptr nocapture, double) nounwind
declare void @jubo_out(ptr nocapture readonly, i64) nounwind
declare i32 @jubo_strcmp(ptr nocapture readonly, i64, ptr nocapture readonly, i64) nounwind memory(argmem: read)
declare i64 @jubo_sum_i64(ptr nocapture readonly, i64, i32) nounwind
declare i64 @jubo_sum_i32(ptr nocapture readonly, i64, i32) nounwind
declare i64 @jubo_sum_u32(ptr nocapture readonly, i64, i32) nounwind
declare i64 @jubo_sum_u8(ptr nocapture readonly, i64, i32) nounwind
declare i64 @jubo_sum_u64(ptr nocapture readonly, i64, i32) nounwind
declare double @jubo_sum_f64(ptr nocapture readonly, i64, i32) nounwind
declare void @jubo_read_file(ptr nocapture, ptr nocapture readonly, i64, i32) nounwind
declare void @jubo_write_file(ptr nocapture readonly, i64, ptr nocapture readonly, i64, i32) nounwind
declare void @jubo_input(ptr nocapture) nounwind
declare void @jubo_args(ptr nocapture) nounwind
declare i64 @jubo_parse_int(ptr nocapture readonly, i64, i32) nounwind
declare double @jubo_parse_float(ptr nocapture readonly, i64, i32) nounwind
declare double @jubo_clock() nounwind
declare i32 @jubo_list_dir(ptr nocapture readonly, i64, ptr nocapture) nounwind
declare i32 @jubo_try_read(ptr nocapture readonly, i64, ptr nocapture) nounwind
declare i32 @jubo_env(ptr nocapture readonly, i64, ptr nocapture) nounwind
declare i32 @jubo_exists(ptr nocapture readonly, i64) nounwind
declare i32 @jubo_open(ptr nocapture readonly, i64) nounwind
declare i32 @jubo_run(ptr nocapture readonly, i64, ptr nocapture readonly, i64, ptr nocapture readonly, i64) nounwind
declare i64 @jubo_now() nounwind
declare void @jubo_par(ptr, ptr, i64, i64) nounwind

; Byte size of n elements, refusing sizes no machine has.
define internal i64 @jb.bytes(i64 %n, i64 %s) alwaysinline nounwind {
  %m = udiv i64 1152921504606846976, %s
  %z = icmp ugt i64 %n, %m
  br i1 %z, label %bad, label %ok, !prof !0
bad:
  call void @jubo_trap_oom()
  unreachable
ok:
  %b = mul nuw nsw i64 %n, %s
  ret i64 %b
}
"#;

/// Small blocks come from per-thread free lists. A block's size is always known when it is
/// freed, so blocks carry no header. The empty asm keeps the optimizer from moving accesses
/// to a block's previous contents past its reuse.
const ALLOC: &str = r#"
@jubo_free_lists = external thread_local(initialexec) global [65 x ptr]
declare ptr @jubo_refill(i64) cold nounwind
define internal ptr @jb.alloc(i64 %n) alwaysinline nounwind {
  %big = icmp ugt i64 %n, 1024
  br i1 %big, label %large, label %small
large:
  %q = call ptr @malloc(i64 %n)
  %z = icmp eq ptr %q, null
  br i1 %z, label %bad, label %okl, !prof !0
bad:
  call void @jubo_trap_oom()
  unreachable
okl:
  ret ptr %q
small:
  %r = add i64 %n, 15
  %c = lshr i64 %r, 4
  %b = call ptr @llvm.threadlocal.address.p0(ptr @jubo_free_lists)
  %s = getelementptr inbounds [65 x ptr], ptr %b, i64 0, i64 %c
  %h = load ptr, ptr %s
  %e = icmp eq ptr %h, null
  br i1 %e, label %fill, label %have, !prof !0
fill:
  %f = call ptr @jubo_refill(i64 %c)
  ret ptr %f
have:
  %x = load ptr, ptr %h
  store ptr %x, ptr %s
  call void asm sideeffect "", "~{memory}"()
  ret ptr %h
}
define internal void @jb.free(ptr %p, i64 %n) alwaysinline nounwind {
  %big = icmp ugt i64 %n, 1024
  br i1 %big, label %large, label %small
large:
  call void @free(ptr %p)
  ret void
small:
  %r = add i64 %n, 15
  %c = lshr i64 %r, 4
  %b = call ptr @llvm.threadlocal.address.p0(ptr @jubo_free_lists)
  %s = getelementptr inbounds [65 x ptr], ptr %b, i64 0, i64 %c
  %h = load ptr, ptr %s
  store ptr %h, ptr %p
  store ptr %p, ptr %s
  ret void
}
define internal void @jb.freed(ptr %p, i64 %n) nounwind {
  %z = icmp eq i64 %n, 0
  br i1 %z, label %end, label %go
go:
  call void @jb.free(ptr %p, i64 %n)
  ret void
end:
  ret void
}
declare nonnull ptr @llvm.threadlocal.address.p0(ptr nonnull)
"#;
/// Plain malloc and free, so that memory checkers can see every block.
const ALLOC_PLAIN: &str = r#"
define internal noalias ptr @jb.alloc(i64 %n) alwaysinline nounwind {
  %p = call ptr @malloc(i64 %n)
  ret ptr %p
}
define internal void @jb.free(ptr %p, i64 %n) alwaysinline nounwind {
  call void @free(ptr %p)
  ret void
}
define internal void @jb.freed(ptr %p, i64 %n) alwaysinline nounwind {
  call void @free(ptr %p)
  ret void
}
"#;

const META: &str = r#"
!0 = !{!"branch_weights", i32 1, i32 1048576}
!1 = !{i64 0, i64 1152921504606846976}
!2 = !{i8 0, i8 2}
!10 = !{!"jubo"}
!11 = !{!"header", !10, i64 0}
!12 = !{!"bool", !10, i64 0}
!13 = !{!"i64", !10, i64 0}
!14 = !{!"i32", !10, i64 0}
!15 = !{!"u8", !10, i64 0}
!16 = !{!"u32", !10, i64 0}
!17 = !{!"u64", !10, i64 0}
!18 = !{!"f64", !10, i64 0}
!19 = !{!"tag", !10, i64 0}
!21 = !{!11, !11, i64 0}
!22 = !{!12, !12, i64 0}
!23 = !{!13, !13, i64 0}
!24 = !{!14, !14, i64 0}
!25 = !{!15, !15, i64 0}
!26 = !{!16, !16, i64 0}
!27 = !{!17, !17, i64 0}
!28 = !{!18, !18, i64 0}
!29 = !{!19, !19, i64 0}
"#;

/// How a variable is reached.
#[derive(Clone, Debug)]
enum Var { Slot(String), Parts(String, String) }
/// Value of an expression.
#[derive(Clone, Debug)]
enum Val { None, S(String), Ptr(String), Parts(String, String) }

pub struct Cg<'a> {
    p: &'a Program,
    strs: String,
    nstr: usize,
    drops: BTreeSet<Ty>,
    clones: BTreeSet<Ty>,
    extra: Vec<String>,
    /// For each function and parameter: may the array's length change?
    resizes: Vec<Vec<bool>>,
    npar: usize,
}

struct Lp { cont: String, brk: String, depth: usize }

struct Fg<'c, 'a> {
    cg: &'c mut Cg<'a>,
    f: &'a Func,
    body: String,
    allocas: String,
    tail: String,
    n: usize,
    vars: Vec<Option<Var>>,
    scopes: Vec<Vec<Local>>,
    loops: Vec<Lp>,
    temps: Vec<(String, Ty)>,
    /// The statement being compiled.
    cur: Option<&'a S>,
    done: bool,
    /// Failed checks jump here instead of stopping the program.
    escape: Option<String>,
    /// Set while writing the copy of a loop whose checks were done up front.
    fast: Option<Rc<Plan>>,
    /// Arithmetic proven not to overflow.
    sure: bool,
    /// Overflow seen so far in a fast loop, by line and width.
    late: BTreeMap<(u32, u8), String>,
}

fn size_align(t: &Types, x: Ty) -> (u64, u64) {
    match &t.list[x] {
        T::Unit => (0, 1),
        T::Bool => (1, 1),
        T::Int { bits, .. } => (*bits as u64 / 8, *bits as u64 / 8),
        T::F64 => (8, 8),
        T::Str | T::Arr(_) => (24, 8),
        T::Struct(s) => pack(t, t.structs[*s].fields.iter().map(|f| f.1)),
        T::Enum(e) if t.enums[*e].heap => (8, 8),
        T::Enum(e) => {
            let p = payload(t, *e);
            if p == 0 { (4, 4) } else { (8 + p, 8) }
        }
    }
}
fn pack(t: &Types, f: impl Iterator<Item = Ty>) -> (u64, u64) {
    let (mut o, mut al) = (0u64, 1u64);
    for x in f { let (s, a) = size_align(t, x); o = o.div_ceil(a) * a + s; al = al.max(a); }
    (o.div_ceil(al) * al, al)
}
fn payload(t: &Types, e: usize) -> u64 {
    t.enums[e].variants.iter().map(|v| pack(t, v.1.iter().copied()).0).max().unwrap_or(0).div_ceil(8) * 8
}

fn resize_analysis(p: &Program) -> Vec<Vec<bool>> {
    let mut r: Vec<Vec<bool>> = p.fns.iter().map(|f| vec![false; f.params.len()]).collect();
    fn ex(e: &Expr, r: &[Vec<bool>], hit: &mut dyn FnMut(&Place)) {
        let arg = |a: &Arg, hit: &mut dyn FnMut(&Place)| match a { Arg::Read(e) | Arg::Own(e) => ex(e, r, hit), Arg::Mut(p) => pl(p, r, hit) };
        match &e.k {
            K::Read(p) => pl(p, r, hit),
            K::Bin(_, a, b) | K::Rep(a, b) => { ex(a, r, hit); ex(b, r, hit); }
            K::Un(_, a) | K::Cast(a) => ex(a, r, hit),
            K::Struct(v) | K::Enum(_, v) | K::Arr(v) => for x in v { ex(x, r, hit); },
            K::Call(f, a) => for (i, x) in a.iter().enumerate() {
                if let Arg::Mut(p) = x { if r[*f][i] { hit(p); } }
                arg(x, hit);
            },
            K::Builtin(b, a) => for x in a {
                if let Arg::Mut(p) = x { if *b != B::Swap { hit(p); } }
                arg(x, hit);
            },
            _ => {}
        }
    }
    fn pl(p: &Place, r: &[Vec<bool>], hit: &mut dyn FnMut(&Place)) { for x in &p.proj { if let Proj::Index(i, _) | Proj::Key(i, _) = x { ex(i, r, hit); } } }
    fn st(b: &[S], r: &[Vec<bool>], hit: &mut dyn FnMut(&Place)) {
        for s in b {
            match s {
                S::Let(_, e) | S::Expr(e) | S::Return(Some(e)) => ex(e, r, hit),
                S::Assign(p, _, e, _) => { hit(p); pl(p, r, hit); ex(e, r, hit); }
                S::If(c, a, b) => { ex(c, r, hit); st(a, r, hit); st(b, r, hit); }
                S::While(c, b) => { ex(c, r, hit); st(b, r, hit); }
                S::For { lo, hi, body, .. } => { ex(lo, r, hit); ex(hi, r, hit); st(body, r, hit); }
                S::ForIn { seq, second, body, .. } => { pl(seq, r, hit); if let Some((_, p)) = second { pl(p, r, hit); } st(body, r, hit); }
                S::Match(p, arms) => { pl(p, r, hit); for a in arms { st(&a.2, r, hit); } }
                S::Block(b) => st(b, r, hit),
                _ => {}
            }
        }
    }
    loop {
        let mut next = r.clone();
        for (i, f) in p.fns.iter().enumerate() {
            st(&f.body, &r, &mut |q| if q.proj.is_empty() {
                if let Some(k) = f.params.iter().position(|x| x.0 == q.base && x.1 == Mode::Mut) { next[i][k] = true; }
            });
        }
        if next == r { return r; }
        r = next;
    }
}

pub fn generate(p: &Program, target: &str, plain: bool) -> String {
    let mut cg = Cg { p, strs: String::new(), nstr: 0, drops: BTreeSet::new(), clones: BTreeSet::new(), extra: vec![], resizes: resize_analysis(p), npar: 0 };
    let mut out = String::new();
    out.push_str(target);
    out.push_str(&DECLS.replace("declare {i64, i1} @llvm.umul.with.overflow.i64.x(i64, i64)\n", ""));
    out.push_str(if plain { ALLOC_PLAIN } else { ALLOC });
    out.push_str(include_str!("text.ll"));
    for op in ["sadd", "uadd", "ssub", "usub", "smul", "umul"] {
        for b in [8, 32, 64] { w!(out, "declare {{i{b}, i1}} @llvm.{op}.with.overflow.i{b}(i{b}, i{b})"); }
    }
    for i in 0..p.types.structs.len() {
        w!(out, "%S{i} = type {{ {} }}", cg.fields(&p.types.structs[i].fields.iter().map(|f| f.1).collect::<Vec<_>>()));
    }
    for i in 0..p.types.enums.len() {
        let n = payload(&p.types, i);
        if p.types.enums[i].heap { w!(out, "%E{i} = type {{ ptr }}"); } else if n == 0 { w!(out, "%E{i} = type {{ i32 }}"); } else { w!(out, "%E{i} = type {{ i32, i32, [{} x i64] }}", n / 8); }
    }
    // Only what main can reach.
    let mut need = vec![false; p.fns.len()];
    let mut todo: Vec<usize> = p.main.into_iter().collect();
    while let Some(i) = todo.pop() {
        if std::mem::replace(&mut need[i], true) { continue; }
        calls(&p.fns[i].body, &mut |f| todo.push(f));
    }
    for (i, f) in p.fns.iter().enumerate() { if need[i] { let s = function(&mut cg, i, f); out.push_str(&unroll_recursion(i, f, s)); } }
    if let Some(m) = p.main { w!(out, "define void @jubo_main() nounwind {{\n  call void @f{m}()\n  ret void\n}}"); }
    let names: Vec<String> = p.files.iter().map(|f| { let mut b = f.clone().into_bytes(); b.push(0); format!("ptr {}", cg.cstr(&b)) }).collect();
    w!(out, "@jubo_files = constant [{} x ptr] [{}]", names.len(), names.join(", "));
    for e in &cg.extra { out.push_str(e); }
    // Helper functions can ask for more helpers.
    let (mut dd, mut dc) = (BTreeSet::new(), BTreeSet::new());
    loop {
        let Some(t) = cg.drops.iter().find(|t| !dd.contains(*t)).copied() else { break };
        dd.insert(t);
        let s = cg.drop_fn(t);
        out.push_str(&s);
    }
    loop {
        let Some(t) = cg.clones.iter().find(|t| !dc.contains(*t)).copied() else { break };
        dc.insert(t);
        let s = cg.clone_fn(t);
        out.push_str(&s);
    }
    out.push_str(&cg.strs);
    out.push_str(META);
    out
}

/// Small functions that call themselves get copies of their own body inlined, so that most
/// of the work happens without a call. LLVM does not do this by itself.
fn unroll_recursion(id: usize, f: &Func, ir: String) -> String {
    let (mut selfs, mut size) = (0, 0);
    crate::check::walk_exprs(&f.body, &mut |e| { size += 1; if matches!(e.k, K::Call(i, _) if i == id) { selfs += 1; } });
    let levels = match (selfs, size) { (0, _) => 0, (1 | 2, 0..=40) => 2, (1..=4, 0..=120) => 1, _ => 0 };
    if levels == 0 { return ir; }
    let me = format!("@f{id}(");
    let mut out = String::new();
    for k in 0..=levels {
        let next = if k == levels { me.clone() } else { format!("@f{id}.{}(", k + 1) };
        for line in ir.lines() {
            if line.starts_with("define ") {
                if k == 0 { out.push_str(line); } else { out.push_str(&line.replacen(&me, &format!("@f{id}.{k}("), 1).replace(" nounwind {", " alwaysinline nounwind {")); }
            } else { out.push_str(&line.replace(&me, &next)); }
            out.push('\n');
        }
    }
    out
}

fn calls(b: &[S], f: &mut dyn FnMut(usize)) { crate::check::walk_calls(b, f); }

impl<'a> Cg<'a> {
    fn ty(&self, t: Ty) -> String {
        match &self.p.types.list[t] {
            T::Unit => "void".into(), T::Bool => "i8".into(), T::Int { bits, .. } => format!("i{bits}"), T::F64 => "double".into(),
            T::Str | T::Arr(_) => "%vec".into(), T::Struct(i) => format!("%S{i}"), T::Enum(i) => format!("%E{i}"),
        }
    }
    /// Type of a scalar while it is in a register.
    fn rty(&self, t: Ty) -> String { if t == BOOL { "i1".into() } else { self.ty(t) } }
    fn fields(&self, f: &[Ty]) -> String { f.iter().map(|t| self.ty(*t)).collect::<Vec<_>>().join(", ") }
    /// Heap cells need no tag when only one variant has a payload.
    fn cell_off(&self, e: usize) -> u64 { if self.p.types.enums[e].variants.iter().filter(|v| !v.1.is_empty()).count() == 1 { 0 } else { 8 } }
    fn cell_size(&self, e: usize, v: usize) -> u64 { self.cell_off(e) + pack(&self.p.types, self.p.types.enums[e].variants[v].1.iter().copied()).0.div_ceil(8) * 8 }
    /// Load the variant number of the enum at `p`. Defines %{t}.t, and %{t}.p for heap enums.
    fn tag_ir(&self, e: usize, p: &str, t: &str) -> String {
        let d = &self.p.types.enums[e];
        if !d.heap { return format!("  %{t}.t = load i32, ptr {p}, !tbaa !29\n"); }
        let mut o = format!("  %{t}.p = load ptr, ptr {p}, !tbaa !21\n  %{t}.i = ptrtoint ptr %{t}.p to i64\n");
        let only = d.variants.iter().position(|v| !v.1.is_empty()).unwrap_or(0);
        w!(o, "  %{t}.s = icmp ult i64 %{t}.i, 4096\n  %{t}.u = trunc i64 %{t}.i to i32\n  %{t}.v = add i32 %{t}.u, -1");
        if self.cell_off(e) == 0 {
            w!(o, "  %{t}.t = select i1 %{t}.s, i32 %{t}.v, i32 {only}");
        } else {
            w!(o, "  br i1 %{t}.s, label %{t}.a, label %{t}.b\n{t}.b:\n  %{t}.l = load i32, ptr %{t}.p, !tbaa !29\n  br label %{t}.c\n{t}.a:\n  br label %{t}.c\n{t}.c:\n  %{t}.t = phi i32 [%{t}.v, %{t}.a], [%{t}.l, %{t}.b]");
        }
        o
    }
    fn size(&self, t: Ty) -> u64 { size_align(&self.p.types, t).0 }
    fn is_seq(&self, t: Ty) -> bool { matches!(self.p.types.list[t], T::Str | T::Arr(_)) }
    fn sgn(&self, t: Ty) -> bool { self.p.types.int(t).map_or(false, |x| x.1) }
    fn cstr(&mut self, b: &[u8]) -> String {
        let mut s = String::new();
        for c in b { let _ = write!(s, "\\{c:02X}"); }
        self.nstr += 1;
        w!(self.strs, "@s{} = private unnamed_addr constant [{} x i8] c\"{s}\"", self.nstr, b.len());
        format!("@s{}", self.nstr)
    }
    fn drop_fn(&mut self, t: Ty) -> String {
        let mut o = format!("define internal void @drop.{t}(ptr nocapture %p) nounwind {{\n");
        match self.p.types.list[t].clone() {
            T::Str | T::Arr(_) => {
                let et = self.p.types.elem(t).unwrap_or(U8);
                w!(o, "  %d = load ptr, ptr %p, !tbaa !21");
                if !self.p.types.copy(et) {
                    self.drops.insert(et);
                    w!(o, "  %lp = getelementptr inbounds %vec, ptr %p, i32 0, i32 1\n  %n = load i64, ptr %lp, !tbaa !21");
                    w!(o, "  %e = icmp eq i64 %n, 0\n  br i1 %e, label %end, label %loop\nloop:\n  %i = phi i64 [0, %0], [%j, %loop]");
                    w!(o, "  %x = getelementptr inbounds {}, ptr %d, i64 %i\n  call void @drop.{et}(ptr %x)\n  %j = add nuw nsw i64 %i, 1", self.ty(et));
                    w!(o, "  %c = icmp eq i64 %j, %n\n  br i1 %c, label %end, label %loop\nend:");
                }
                w!(o, "  %cp = getelementptr inbounds %vec, ptr %p, i32 0, i32 2\n  %cap = load i64, ptr %cp, !tbaa !21\n  %by = mul nuw nsw i64 %cap, {}\n  call void @jb.freed(ptr %d, i64 %by)", self.size(et));
            }
            T::Struct(s) => for (i, f) in self.p.types.structs[s].fields.iter().enumerate() {
                if !self.p.types.copy(f.1) {
                    self.drops.insert(f.1);
                    w!(o, "  %f{i} = getelementptr inbounds %S{s}, ptr %p, i32 0, i32 {i}\n  call void @drop.{}(ptr %f{i})", f.1);
                }
            },
            T::Enum(e) => {
                let heap = self.p.types.enums[e].heap;
                self.enum_walk(e, &mut o, "p", &mut |cg, o, v, i, lt, ty| {
                    if !cg.p.types.copy(ty) {
                        cg.drops.insert(ty);
                        w!(o, "  %x{v}.{i} = getelementptr inbounds {lt}, ptr %y{v}, i32 0, i32 {i}\n  call void @drop.{ty}(ptr %x{v}.{i})");
                    }
                }, &mut |cg, o, v| if heap { w!(o, "  call void @jb.free(ptr %h.p, i64 {})", cg.cell_size(e, v)); });
            }
            _ => {}
        }
        o.push_str("  ret void\n}\n");
        o
    }
    /// Switch over the variants of the enum at %p, visiting every payload field.
    fn enum_walk(&mut self, e: usize, o: &mut String, p: &str, f: &mut dyn FnMut(&mut Self, &mut String, usize, usize, &str, Ty), done: &mut dyn FnMut(&mut Self, &mut String, usize)) {
        let vs = self.p.types.enums[e].variants.clone();
        let heap = self.p.types.enums[e].heap;
        o.push_str(&self.tag_ir(e, &format!("%{p}"), "h"));
        if heap { w!(o, "  %y = getelementptr i8, ptr %h.p, i64 {}", self.cell_off(e)); } else { w!(o, "  %y = getelementptr inbounds %E{e}, ptr %{p}, i32 0, i32 2"); }
        // Empty variants, and moved-from values, have nothing to visit.
        w!(o, "  switch i32 %h.t, label %end [{}]", (0..vs.len()).filter(|i| !vs[*i].1.is_empty()).map(|i| format!("i32 {i}, label %v{i}")).collect::<Vec<_>>().join(" "));
        for (v, (_, tys)) in vs.iter().enumerate() {
            if tys.is_empty() { continue; }
            w!(o, "v{v}:\n  %y{v} = getelementptr inbounds i8, ptr %y, i64 0");
            let lt = format!("{{ {} }}", self.fields(tys));
            for (i, t) in tys.iter().enumerate() { f(self, o, v, i, &lt, *t); }
            done(self, o, v);
            w!(o, "  br label %end");
        }
        w!(o, "end:");
    }
    fn clone_fn(&mut self, t: Ty) -> String {
        let mut o = String::new();
        match self.p.types.list[t].clone() {
            T::Str | T::Arr(_) => {
                let et = self.p.types.elem(t).unwrap_or(U8);
                let (ety, sz) = (self.ty(et), self.size(et));
                w!(o, "define internal void @clone.{t}(ptr noalias nocapture %q, ptr nocapture readonly %d, i64 %n) nounwind {{");
                w!(o, "  %l1 = getelementptr inbounds %vec, ptr %q, i32 0, i32 1\n  %l2 = getelementptr inbounds %vec, ptr %q, i32 0, i32 2");
                w!(o, "  store i64 %n, ptr %l1, !tbaa !21\n  store i64 %n, ptr %l2, !tbaa !21\n  store ptr null, ptr %q, !tbaa !21");
                w!(o, "  %e = icmp eq i64 %n, 0\n  br i1 %e, label %end, label %go\ngo:\n  %b = call i64 @jb.bytes(i64 %n, i64 {sz})\n  %m = call ptr @jb.alloc(i64 %b)\n  store ptr %m, ptr %q, !tbaa !21");
                if self.p.types.copy(et) {
                    w!(o, "  call void @llvm.memcpy.p0.p0.i64(ptr %m, ptr %d, i64 %b, i1 false)\n  br label %end");
                } else {
                    w!(o, "  br label %loop\nloop:\n  %i = phi i64 [0, %go], [%j, %loop]\n  %x = getelementptr inbounds {ety}, ptr %d, i64 %i\n  %y = getelementptr inbounds {ety}, ptr %m, i64 %i");
                    self.clone_at(&mut o, et, "%y", "%x", "e");
                    w!(o, "  %j = add nuw nsw i64 %i, 1\n  %c = icmp eq i64 %j, %n\n  br i1 %c, label %end, label %loop");
                }
                w!(o, "end:");
            }
            T::Struct(s) => {
                w!(o, "define internal void @clone.{t}(ptr noalias nocapture %q, ptr nocapture readonly %p) nounwind {{");
                w!(o, "  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 {}, i1 false)", self.size(t));
                for (i, f) in self.p.types.structs[s].fields.iter().enumerate() {
                    if !self.p.types.copy(f.1) {
                        w!(o, "  %a{i} = getelementptr inbounds %S{s}, ptr %q, i32 0, i32 {i}\n  %b{i} = getelementptr inbounds %S{s}, ptr %p, i32 0, i32 {i}");
                        self.clone_at(&mut o, f.1, &format!("%a{i}"), &format!("%b{i}"), &format!("f{i}"));
                    }
                }
            }
            T::Enum(e) if self.p.types.enums[e].heap => {
                w!(o, "define internal void @clone.{t}(ptr noalias nocapture %q, ptr nocapture readonly %p) nounwind {{");
                w!(o, "  %w = load ptr, ptr %p, !tbaa !21\n  store ptr %w, ptr %q, !tbaa !21");
                let off = self.cell_off(e);
                self.enum_walk(e, &mut o, "p", &mut |cg, o, v, i, lt, ty| {
                    if i == 0 {
                        let n = cg.cell_size(e, v);
                        w!(o, "  %m{v} = call ptr @jb.alloc(i64 {n})\n  call void @llvm.memcpy.p0.p0.i64(ptr %m{v}, ptr %h.p, i64 {n}, i1 false)\n  store ptr %m{v}, ptr %q, !tbaa !21\n  %z{v} = getelementptr inbounds i8, ptr %m{v}, i64 {off}");
                    }
                    if !cg.p.types.copy(ty) {
                        w!(o, "  %x{v}.{i} = getelementptr inbounds {lt}, ptr %y{v}, i32 0, i32 {i}\n  %w{v}.{i} = getelementptr inbounds {lt}, ptr %z{v}, i32 0, i32 {i}");
                        cg.clone_at(o, ty, &format!("%w{v}.{i}"), &format!("%x{v}.{i}"), &format!("v{v}.{i}"));
                    }
                }, &mut |_, _, _| {});
            }
            T::Enum(e) => {
                w!(o, "define internal void @clone.{t}(ptr noalias nocapture %q, ptr nocapture readonly %p) nounwind {{");
                w!(o, "  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 {}, i1 false)\n  %z = getelementptr inbounds %E{e}, ptr %q, i32 0, i32 2", self.size(t));
                self.enum_walk(e, &mut o, "p", &mut |cg, o, v, i, lt, ty| {
                    if !cg.p.types.copy(ty) {
                        w!(o, "  %x{v}.{i} = getelementptr inbounds {lt}, ptr %y{v}, i32 0, i32 {i}\n  %w{v}.{i} = getelementptr inbounds {lt}, ptr %z, i32 0, i32 {i}");
                        cg.clone_at(o, ty, &format!("%w{v}.{i}"), &format!("%x{v}.{i}"), &format!("v{v}.{i}"));
                    }
                }, &mut |_, _, _| {});
            }
            _ => {}
        }
        o.push_str("  ret void\n}\n");
        o
    }
    fn clone_at(&mut self, o: &mut String, t: Ty, dst: &str, src: &str, tag: &str) {
        self.clones.insert(t);
        if self.is_seq(t) {
            w!(o, "  %{tag}.d = load ptr, ptr {src}, !tbaa !21\n  %{tag}.l = getelementptr inbounds %vec, ptr {src}, i32 0, i32 1\n  %{tag}.n = load i64, ptr %{tag}.l, !tbaa !21, !range !1");
            w!(o, "  call void @clone.{t}(ptr {dst}, ptr %{tag}.d, i64 %{tag}.n)");
        } else { w!(o, "  call void @clone.{t}(ptr {dst}, ptr {src})"); }
    }
}

fn function<'a>(cg: &mut Cg<'a>, id: usize, f: &'a Func) -> String {
    let mut ps: Vec<String> = vec![];
    let mut vars: Vec<Option<Var>> = vec![None; f.locals.len()];
    let mut owned = vec![];
    let mut pre = String::new();
    let agg_ret = !cg.p.types.scalar(f.ret);
    if agg_ret { ps.push(format!("ptr noalias nocapture sret({}) %ret", cg.ty(f.ret))); }
    for (i, (l, mode, t)) in f.params.iter().enumerate() {
        if cg.p.types.scalar(*t) && *mode != Mode::Mut {
            ps.push(format!("{} %a{i}", cg.rty(*t)));
            w!(pre, "  %v{l} = alloca {}", cg.ty(*t));
            if *t == BOOL { w!(pre, "  %az{i} = zext i1 %a{i} to i8\n  store i8 %az{i}, ptr %v{l}, !tbaa !22"); } else { w!(pre, "  store {} %a{i}, ptr %v{l}, !tbaa !{}", cg.ty(*t), tb(*t)); }
            vars[*l] = Some(Var::Slot(format!("%v{l}")));
        } else if cg.is_seq(*t) && *mode != Mode::Own && !cg.resizes[id][i] {
            ps.push(format!("ptr noalias nocapture{} %a{i}, i64 %n{i}", if *mode == Mode::Read { " readonly" } else { "" }));
            w!(pre, "  %ns{i} = icmp ult i64 %n{i}, 1152921504606846976\n  call void @llvm.assume(i1 %ns{i})");
            vars[*l] = Some(Var::Parts(format!("%a{i}"), format!("%n{i}")));
        } else {
            ps.push(format!("ptr noalias nocapture{} dereferenceable({}) %a{i}", if *mode == Mode::Read { " readonly" } else { "" }, cg.size(*t)));
            vars[*l] = Some(Var::Slot(format!("%a{i}")));
            if *mode == Mode::Own && !cg.p.types.copy(*t) { owned.push(*l); }
        }
    }
    let rt = if agg_ret { "void".to_string() } else { cg.rty(f.ret) };
    let mut g = Fg { cg, f, body: String::new(), allocas: pre, tail: String::new(), n: 0, vars, scopes: vec![owned], loops: vec![], temps: vec![], cur: None, done: false, escape: None, fast: None, sure: false, late: BTreeMap::new() };
    g.stmts(&f.body);
    if !g.done { g.drop_scopes(0); if f.ret == UNIT { g.o("ret void"); } else { g.o("unreachable"); } }
    format!("define internal {rt} @f{id}({}) nounwind {{\n{}  br label %body\nbody:\n{}{}}}\n", ps.join(", "), g.allocas, g.body, g.tail)
}

fn tb(t: Ty) -> usize {
    match t { BOOL => 22, I64 => 23, I32 => 24, U8 => 25, U32 => 26, U64 => 27, _ => 28 }
}

impl<'c, 'a> Fg<'c, 'a> {
    fn o(&mut self, s: impl AsRef<str>) { w!(self.body, "  {}", s.as_ref()); }
    fn t(&mut self) -> String { self.n += 1; format!("%t{}", self.n) }
    fn def(&mut self, s: impl AsRef<str>) -> String { let t = self.t(); w!(self.body, "  {t} = {}", s.as_ref()); t }
    fn lbl(&mut self) -> String { self.n += 1; format!("L{}", self.n) }
    fn start(&mut self, l: &str) { w!(self.body, "{l}:"); self.done = false; }
    fn jump(&mut self, l: &str) { if !self.done { self.o(format!("br label %{l}")); } self.done = true; }
    fn slot(&mut self, ty: &str) -> String { self.n += 1; let t = format!("%s{}", self.n); w!(self.allocas, "  {t} = alloca {ty}, align 8"); t }
    /// Branch to a cold block that runs `call` when `bad` holds.
    fn guard(&mut self, bad: &str, call: String) {
        if let Some(s) = self.escape.clone() {
            let ok = self.lbl();
            self.o(format!("br i1 {bad}, label %{s}, label %{ok}, !prof !0"));
            self.start(&ok);
            return;
        }
        let (l, ok) = (self.lbl(), self.lbl());
        self.o(format!("br i1 {bad}, label %{l}, label %{ok}, !prof !0"));
        w!(self.tail, "{l}:\n  call void {call}\n  unreachable");
        self.start(&ok);
    }
    fn scalar(&self, t: Ty) -> bool { self.cg.p.types.scalar(t) }
    fn copy(&self, t: Ty) -> bool { self.cg.p.types.copy(t) }
    fn load(&mut self, t: Ty, p: &str) -> String {
        if t == BOOL { let b = self.def(format!("load i8, ptr {p}, !tbaa !22, !range !2")); return self.def(format!("trunc i8 {b} to i1")); }
        let ty = self.cg.ty(t);
        self.def(format!("load {ty}, ptr {p}, !tbaa !{}", tb(t)))
    }
    fn store(&mut self, t: Ty, v: &str, p: &str) {
        if t == BOOL { let b = self.def(format!("zext i1 {v} to i8")); self.o(format!("store i8 {b}, ptr {p}, !tbaa !22")); return; }
        let ty = self.cg.ty(t);
        self.o(format!("store {ty} {v}, ptr {p}, !tbaa !{}", tb(t)));
    }
    fn memcpy(&mut self, d: &str, s: &str, n: &str) { self.o(format!("call void @llvm.memcpy.p0.p0.i64(ptr {d}, ptr {s}, i64 {n}, i1 false)")); }
    fn copy_val(&mut self, t: Ty, d: &str, s: &str) { let n = self.cg.size(t).to_string(); self.memcpy(d, s, &n); }
    fn zero(&mut self, t: Ty, p: &str) { let n = self.cg.size(t); self.o(format!("call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 {n}, i1 false)")); }
    fn vf(&mut self, p: &str, i: u8) -> String { self.def(format!("getelementptr inbounds %vec, ptr {p}, i32 0, i32 {i}")) }
    fn set_vec(&mut self, p: &str, d: &str, n: &str, c: &str) {
        self.o(format!("store ptr {d}, ptr {p}, !tbaa !21"));
        let a = self.vf(p, 1);
        self.o(format!("store i64 {n}, ptr {a}, !tbaa !21"));
        let a = self.vf(p, 2);
        self.o(format!("store i64 {c}, ptr {a}, !tbaa !21"));
    }
    fn load_parts(&mut self, p: &str) -> (String, String) {
        let d = self.def(format!("load ptr, ptr {p}, !tbaa !21"));
        let a = self.vf(p, 1);
        let n = self.def(format!("load i64, ptr {a}, !tbaa !21, !range !1"));
        (d, n)
    }
    fn parts(&mut self, v: Val) -> (String, String) {
        match v { Val::Parts(d, n) => (d, n), Val::Ptr(p) => self.load_parts(&p), _ => ("null".into(), "0".into()) }
    }
    fn drop_at(&mut self, t: Ty, p: &str) {
        if let Some(et) = self.cg.p.types.elem(t) {
            if self.copy(et) {
                let d = self.def(format!("load ptr, ptr {p}, !tbaa !21"));
                let cp = self.vf(p, 2);
                let c = self.def(format!("load i64, ptr {cp}, !tbaa !21, !range !1"));
                let b = self.def(format!("mul nuw nsw i64 {c}, {}", self.cg.size(et)));
                self.o(format!("call void @jb.freed(ptr {d}, i64 {b})"));
                return;
            }
        }
        self.cg.drops.insert(t);
        self.o(format!("call void @drop.{t}(ptr {p})"));
    }
    fn temp(&mut self, t: Ty) -> String { let ty = self.cg.ty(t); self.slot(&ty) }
    /// A temporary that owns memory: freed when the statement ends.
    fn keep(&mut self, t: Ty, p: &str) {
        if !self.copy(t) {
            let n = self.cg.size(t);
            w!(self.allocas, "  call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 {n}, i1 false)");
            self.temps.push((p.into(), t));
        }
    }
    fn flush(&mut self) {
        for (p, t) in std::mem::take(&mut self.temps) { self.drop_at(t, &p); self.zero(t, &p); }
    }
    fn drop_scopes(&mut self, from: usize) {
        let ls: Vec<Local> = self.scopes[from..].iter().rev().flat_map(|s| s.iter().rev().copied()).collect();
        for l in ls { if let Some(Var::Slot(p)) = self.vars[l].clone() { self.drop_at(self.f.locals[l].ty, &p); } }
    }

    fn stmts(&mut self, b: &'a [S]) { for s in b { if self.done { return; } self.stmt(s); } }
    fn block(&mut self, b: &'a [S]) {
        self.scopes.push(vec![]);
        self.stmts(b);
        let d = self.scopes.len() - 1;
        if !self.done { self.drop_scopes(d); }
        self.scopes.pop();
    }
    /// Make `l` stand for element `i` of the array at `d`.
    fn bind_elem(&mut self, l: Local, t: Ty, d: &str, i: &str) {
        let ty = self.cg.ty(t);
        let x = self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {i}"));
        if self.scalar(t) { let v = self.load(t, &x); let p = self.declare(l); self.store(t, &v, &p); } else { self.vars[l] = Some(Var::Slot(x)); }
    }
    fn declare(&mut self, l: Local) -> String {
        let t = self.f.locals[l].ty;
        let p = self.temp(t);
        self.vars[l] = Some(Var::Slot(p.clone()));
        p
    }
    fn stmt(&mut self, s: &'a S) {
        self.cur = Some(s);
        match s {
            S::Let(l, e) => {
                let p = self.declare(*l);
                if self.fast.as_ref().map_or(false, |f| f.affine.contains(l)) {
                    self.sure = true;
                    let v = self.sc(e);
                    self.sure = false;
                    self.store(I64, &v, &p);
                    return;
                }
                self.into(e, &p);
                self.flush();
                if !self.copy(e.ty) { if let Some(s) = self.scopes.last_mut() { s.push(*l); } }
            }
            S::Assign(p, op, e, line) => {
                if self.scalar(p.ty) {
                    let v = self.sc(e);
                    let a = self.addr(p);
                    let v = match op {
                        None => v,
                        Some(o) => {
                            let old = self.load(p.ty, &a);
                            self.sure = p.proj.is_empty() && self.fast.as_ref().map_or(false, |f| f.totals.contains_key(&p.base));
                            let v = self.arith(*o, p.ty, &old, &v, e.ty, *line);
                            self.sure = false;
                            v
                        }
                    };
                    self.store(p.ty, &v, &a);
                } else {
                    let tmp = self.temp(p.ty);
                    self.into(e, &tmp);
                    let a = self.addr(p);
                    if !self.copy(p.ty) { self.drop_at(p.ty, &a); }
                    self.copy_val(p.ty, &a, &tmp);
                }
                self.flush();
            }
            S::Expr(e) => { self.ex(e); self.flush(); }
            S::If(c, a, b) => {
                let c = self.sc(c);
                self.flush();
                let (la, lb, le) = (self.lbl(), self.lbl(), self.lbl());
                let els = if b.is_empty() { &le } else { &lb };
                self.o(format!("br i1 {c}, label %{la}, label %{els}"));
                self.start(&la);
                self.block(a);
                let da = self.done;
                self.jump(&le);
                let mut db = false;
                if !b.is_empty() { self.start(&lb); self.block(b); db = self.done; self.jump(&le); }
                if da && db { self.done = true; } else { self.start(&le); }
            }
            S::While(c, b) => {
                let (lc, lb, le) = (self.lbl(), self.lbl(), self.lbl());
                self.jump(&lc);
                self.start(&lc);
                let endless = matches!(c.k, K::Bool(true));
                if endless { self.o(format!("br label %{lb}")); } else {
                    let c = self.sc(c);
                    self.flush();
                    self.o(format!("br i1 {c}, label %{lb}, label %{le}"));
                }
                self.start(&lb);
                self.loops.push(Lp { cont: lc.clone(), brk: le.clone(), depth: self.scopes.len() });
                self.block(b);
                self.loops.pop();
                self.jump(&lc);
                self.start(&le);
                if endless && !has_break(b) { self.o("unreachable"); self.done = true; }
            }
            S::For { var, lo, hi, body, par } => {
                let l = self.sc(lo);
                let h = self.sc(hi);
                self.flush();
                if *par { self.par(*var, &l, &h, body); return; }
                self.range(*var, &l, &h, body);
            }
            S::ForIn { idx, var, seq, second, body } => {
                let v = self.read(seq);
                let (d, n) = self.parts(v);
                let other = second.as_ref().map(|(l, p)| { let v = self.read(p); let (d, m) = self.parts(v); (*l, d, m) });
                self.flush();
                if let Some((_, _, m)) = &other {
                    let bad = self.def(format!("icmp ne i64 {m}, {n}"));
                    self.guard(&bad, format!("@jubo_trap_index(i64 {m}, i64 {n}, i32 1, i32 0)"));
                }
                let et = self.f.locals[*var].ty;
                let ip = self.slot("i64");
                self.o(format!("store i64 0, ptr {ip}, !tbaa !23"));
                let (lb, ln, le) = (self.lbl(), self.lbl(), self.lbl());
                let c = self.def(format!("icmp eq i64 {n}, 0"));
                self.o(format!("br i1 {c}, label %{le}, label %{lb}"));
                self.start(&lb);
                let i = self.load(I64, &ip);
                self.bind_elem(*var, et, &d, &i);
                if let Some((l, d, _)) = &other { self.bind_elem(*l, self.f.locals[*l].ty, d, &i); }
                if let Some(l) = idx { let p = self.declare(*l); self.store(I64, &i, &p); }
                self.loops.push(Lp { cont: ln.clone(), brk: le.clone(), depth: self.scopes.len() });
                self.block(body);
                self.loops.pop();
                self.jump(&ln);
                self.start(&ln);
                let i = self.load(I64, &ip);
                let j = self.def(format!("add nuw nsw i64 {i}, 1"));
                self.o(format!("store i64 {j}, ptr {ip}, !tbaa !23"));
                let c = self.def(format!("icmp eq i64 {j}, {n}"));
                self.o(format!("br i1 {c}, label %{le}, label %{lb}"));
                self.start(&le);
            }
            S::Match(p, arms) => {
                let a = self.addr(p);
                self.flush();
                let T::Enum(eid) = self.cg.p.types.list[p.ty] else { return };
                let heap = self.cg.p.types.enums[eid].heap;
                self.n += 1;
                let h = format!("h{}", self.n);
                let s = self.cg.tag_ir(eid, &a, &h);
                self.body.push_str(&s);
                let tag = format!("%{h}.t");
                let le = self.lbl();
                let ls: Vec<String> = arms.iter().map(|_| self.lbl()).collect();
                let mut other = None;
                let mut sw = String::new();
                for (arm, l) in arms.iter().zip(&ls) { match arm.0 { Some(i) => { let _ = write!(sw, " i32 {i}, label %{l}"); } None => other = Some(l.clone()) } }
                let dflt = match other { Some(l) => l, None => { let l = self.lbl(); w!(self.tail, "{l}:\n  unreachable"); l } };
                self.o(format!("switch i32 {tag}, label %{dflt} [{sw} ]"));
                let mut open = false;
                for (arm, l) in arms.iter().zip(&ls) {
                    self.start(l);
                    if let Some(i) = arm.0 {
                        let tys = &self.cg.p.types.enums[eid].variants[i].1;
                        if !tys.is_empty() {
                            let lt = format!("{{ {} }}", self.cg.fields(tys));
                            let y = if heap { self.def(format!("getelementptr inbounds i8, ptr %{h}.p, i64 {}", self.cg.cell_off(eid))) } else { self.def(format!("getelementptr inbounds %E{eid}, ptr {a}, i32 0, i32 2")) };
                            for (j, (b, t)) in arm.1.iter().zip(tys).enumerate() {
                                let x = self.def(format!("getelementptr inbounds {lt}, ptr {y}, i32 0, i32 {j}"));
                                if self.scalar(*t) { let v = self.load(*t, &x); let q = self.declare(*b); self.store(*t, &v, &q); } else { self.vars[*b] = Some(Var::Slot(x)); }
                            }
                        }
                    }
                    self.block(&arm.2);
                    open |= !self.done;
                    self.jump(&le);
                }
                if open { self.start(&le); } else { self.done = true; }
            }
            S::Return(e) => {
                let mut v = "".to_string();
                if let Some(e) = e {
                    if self.scalar(e.ty) { v = self.sc(e); } else { self.into(e, "%ret"); }
                }
                self.flush();
                self.drop_scopes(0);
                match e { Some(e) if self.scalar(e.ty) => { let t = self.cg.rty(e.ty); self.o(format!("ret {t} {v}")); } _ => self.o("ret void") }
                self.done = true;
            }
            S::Break | S::Continue => {
                if let Some(lp) = self.loops.last() {
                    let (d, l) = (lp.depth, if matches!(s, S::Break) { lp.brk.clone() } else { lp.cont.clone() });
                    self.drop_scopes(d);
                    self.jump(&l);
                }
            }
            S::Block(b) => self.block(b),
        }
    }
    /// `for var in l..h`, with checks moved out of the loop where that is possible.
    fn range(&mut self, var: Local, l: &str, h: &str, body: &'a [S]) {
        let pl = if self.fast.is_none() { plan(&self.cg.p.types, self.f, var, body) } else { None };
        let Some(pl) = pl else { self.range_plain(var, l, h, body); return };
        let (pre, slow, end) = (self.lbl(), self.lbl(), self.lbl());
        let c = self.def(format!("icmp slt i64 {l}, {h}"));
        self.o(format!("br i1 {c}, label %{pre}, label %{end}"));
        self.start(&pre);
        self.escape = Some(slow.clone());
        let last = self.def(format!("add nsw i64 {h}, -1"));
        for x in [l, &last] {
            let p = self.declare(var);
            self.store(I64, x, &p);
            self.dry(body, &pl);
        }
        if !pl.totals.is_empty() {
            let r = self.def(format!("call {{i64, i1}} @llvm.ssub.with.overflow.i64(i64 {h}, i64 {l})"));
            let o = self.def(format!("extractvalue {{i64, i1}} {r}, 1"));
            self.guard(&o, String::new());
            let n = self.def(format!("extractvalue {{i64, i1}} {r}, 0"));
            for (s, b) in &pl.totals {
                let bad = self.def(format!("icmp ugt i64 {n}, {}", (1u64 << 62) / (*b).max(1)));
                self.guard(&bad, String::new());
                if let Some(Var::Slot(p)) = self.vars[*s].clone() {
                    let v = self.load(I64, &p);
                    let v = self.def(format!("add i64 {v}, {}", 1u64 << 62));
                    let bad = self.def(format!("icmp ugt i64 {v}, {}", 1u64 << 63));
                    self.guard(&bad, String::new());
                }
            }
        }
        self.escape = None;
        self.late.clear();
        // Notes about overflow start clean each time the loop is entered.
        let mark = self.body.len();
        self.fast = Some(Rc::new(pl));
        self.range_plain(var, l, h, body);
        self.fast = None;
        let late = std::mem::take(&mut self.late);
        let mut init = String::new();
        for ((_, b), s) in &late { w!(init, "  store i{b} 0, ptr {s}"); }
        self.body.insert_str(mark, &init);
        for ((line, b), s) in &late {
            let v = self.def(format!("load i{b}, ptr {s}"));
            let bad = self.def(format!("icmp slt i{b} {v}, 0"));
            self.guard(&bad, format!("@jubo_trap_overflow(i32 {line})"));
        }
        self.jump(&end);
        self.start(&slow);
        self.range_plain(var, l, h, body);
        self.jump(&end);
        self.start(&end);
    }
    /// Compute every dropped check of the body once, for the current value of the loop variable.
    fn dry(&mut self, b: &'a [S], pl: &Plan) {
        for s in b {
            match s {
                S::Let(l, e) => {
                    if pl.affine.contains(l) { let v = self.sc(e); let p = self.declare(*l); self.store(I64, &v, &p); } else { self.dry_ex(e, pl); }
                }
                S::Assign(p, _, e, _) => { self.dry_ex(e, pl); self.dry_place(p, pl); }
                S::If(c, a, b) => { self.dry_ex(c, pl); self.dry(a, pl); self.dry(b, pl); }
                S::Block(a) => self.dry(a, pl),
                _ => {}
            }
        }
    }
    fn dry_ex(&mut self, e: &'a Expr, pl: &Plan) {
        match &e.k {
            K::Read(p) => self.dry_place(p, pl),
            K::Bin(_, a, b) => { self.dry_ex(a, pl); self.dry_ex(b, pl); }
            K::Un(_, a) | K::Cast(a) => self.dry_ex(a, pl),
            K::Builtin(_, a) => for a in a { if let Arg::Read(e) = a { self.dry_ex(e, pl); } },
            _ => {}
        }
    }
    fn dry_place(&mut self, p: &'a Place, pl: &Plan) {
        let keep = pl.dropped(p);
        let n = keep.iter().take_while(|k| **k).count();
        let mut seen = 0;
        let mut cut = 0;
        for x in &p.proj {
            if let Proj::Index(e, _) = x { if seen == n { self.dry_ex(e, pl); break; } seen += 1; cut = cut.max(seen); }
        }
        self.walk_some(p, cut);
        // Indexes after the first kept check may contain places of their own.
        let mut k = 0;
        for x in &p.proj { if let Proj::Index(e, _) = x { k += 1; if k > n + 1 { self.dry_ex(e, pl); } } }
    }
    fn range_plain(&mut self, var: Local, l: &str, h: &str, body: &'a [S]) {
        let t = self.f.locals[var].ty;
        let sg = self.cg.sgn(t);
        let ty = self.cg.ty(t);
        let p = self.declare(var);
        self.store(t, l, &p);
        let (lb, ln, le) = (self.lbl(), self.lbl(), self.lbl());
        let c = self.def(format!("icmp {} {ty} {l}, {h}", if sg { "slt" } else { "ult" }));
        self.o(format!("br i1 {c}, label %{lb}, label %{le}"));
        self.start(&lb);
        self.loops.push(Lp { cont: ln.clone(), brk: le.clone(), depth: self.scopes.len() });
        self.block(body);
        self.loops.pop();
        self.jump(&ln);
        self.start(&ln);
        let i = self.load(t, &p);
        // i < h, so i + 1 cannot overflow.
        let j = self.def(format!("add {} {ty} {i}, 1", if sg { "nsw" } else { "nuw" }));
        self.store(t, &j, &p);
        let c = self.def(format!("icmp {} {ty} {j}, {h}", if sg { "slt" } else { "ult" }));
        self.o(format!("br i1 {c}, label %{lb}, label %{le}"));
        self.start(&le);
    }
    /// Move the loop body into its own function so threads can run ranges of it.
    fn par(&mut self, var: Local, lo: &str, hi: &str, body: &'a [S]) {
        let mut used = BTreeMap::new();
        walk(body, &mut |p, _| { used.insert(p.base, ()); });
        let caps: Vec<(Local, Var)> = used.keys().filter(|l| **l != var).filter_map(|l| self.vars[*l].clone().map(|v| (*l, v))).collect();
        let ctx = self.slot(&format!("[{} x i64]", caps.len() * 2 + 1));
        let mut inner = String::new();
        let mut vars: Vec<Option<Var>> = vec![None; self.f.locals.len()];
        for (i, (l, v)) in caps.iter().enumerate() {
            let (a, b) = match v { Var::Slot(p) => (p.clone(), None), Var::Parts(d, n) => (d.clone(), Some(n.clone())) };
            let q = self.def(format!("getelementptr inbounds i64, ptr {ctx}, i64 {}", i * 2));
            self.o(format!("store ptr {a}, ptr {q}, !tbaa !21"));
            w!(inner, "  %cq{i} = getelementptr inbounds i64, ptr %ctx, i64 {}\n  %cp{i} = load ptr, ptr %cq{i}, !tbaa !21", i * 2);
            vars[*l] = Some(match b {
                None => Var::Slot(format!("%cp{i}")),
                Some(n) => {
                    let q = self.def(format!("getelementptr inbounds i64, ptr {ctx}, i64 {}", i * 2 + 1));
                    self.o(format!("store i64 {n}, ptr {q}, !tbaa !21"));
                    w!(inner, "  %cr{i} = getelementptr inbounds i64, ptr %ctx, i64 {}\n  %cn{i} = load i64, ptr %cr{i}, !tbaa !21, !range !1", i * 2 + 1);
                    Var::Parts(format!("%cp{i}"), format!("%cn{i}"))
                }
            });
        }
        let id = self.cg.npar;
        self.cg.npar += 1;
        let mut g = Fg { cg: &mut *self.cg, f: self.f, body: String::new(), allocas: inner, tail: String::new(), n: 0, vars, scopes: vec![], loops: vec![], temps: vec![], cur: None, done: false, escape: None, fast: None, sure: false, late: BTreeMap::new() };
        g.range(var, "%lo", "%hi", body);
        let s = format!("define internal void @par{id}(ptr noalias nocapture readonly %ctx, i64 %lo, i64 %hi) nounwind {{\n{}  br label %body\nbody:\n{}  ret void\n{}}}\n", g.allocas, g.body, g.tail);
        self.cg.extra.push(s);
        self.o(format!("call void @jubo_par(ptr @par{id}, ptr {ctx}, i64 {lo}, i64 {hi})"));
    }

    // ---- places ----
    fn walk_place(&mut self, p: &'a Place) -> Val { self.walk_some(p, usize::MAX) }
    /// Follow a place through at most `max` indexes.
    fn walk_some(&mut self, p: &'a Place, max: usize) -> Val {
        let dropped = self.fast.as_ref().map(|f| f.dropped(p)).unwrap_or_default();
        let mut k = 0;
        let mut cur = match self.vars[p.base].clone() { Some(Var::Slot(s)) => Val::Ptr(s), Some(Var::Parts(d, n)) => Val::Parts(d, n), None => Val::None };
        let mut t = self.f.locals[p.base].ty;
        for x in &p.proj {
            match x {
                Proj::Field(i) => {
                    if let (T::Struct(s), Val::Ptr(q)) = (&self.cg.p.types.list[t], &cur) {
                        let (s, q) = (*s, q.clone());
                        t = self.cg.p.types.structs[s].fields[*i].1;
                        cur = Val::Ptr(self.def(format!("getelementptr inbounds %S{s}, ptr {q}, i32 0, i32 {i}")));
                    }
                }
                Proj::Key(c, line) => {
                    let (K::Call(f, a), Val::Ptr(m)) = (&c.k, &cur) else { return Val::None };
                    let m = m.clone();
                    let Some(Arg::Read(key)) = a.first() else { return Val::None };
                    let key = if self.scalar(key.ty) { let v = self.sc(key); format!("{} {v}", self.cg.rty(key.ty)) } else { let v = self.ex(key); let (d, n) = self.parts(v); format!("ptr {d}, i64 {n}") };
                    let j = self.def(format!("call i64 @f{f}(ptr {m}, {key})"));
                    let bad = self.def(format!("icmp slt i64 {j}, 0"));
                    self.guard(&bad, format!("@jubo_trap_key(i32 {line})"));
                    let T::Struct(s) = self.cg.p.types.list[t] else { return Val::None };
                    let vals = self.cg.p.types.structs[s].fields[1].1;
                    let q = self.def(format!("getelementptr inbounds %S{s}, ptr {m}, i32 0, i32 1"));
                    let (d, _) = self.load_parts(&q);
                    t = self.cg.p.types.elem(vals).unwrap_or(U8);
                    let ty = self.cg.ty(t);
                    // The prelude keeps keys and values the same length, so j is in range.
                    cur = Val::Ptr(self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {j}")));
                }
                Proj::Index(e, line) => {
                    if k == max { return Val::None; }
                    let sure = dropped.get(k) == Some(&true);
                    k += 1;
                    let was = std::mem::replace(&mut self.sure, sure);
                    let v = self.sc(e);
                    self.sure = was;
                    let i = self.to64(&v, e.ty);
                    let (d, n) = self.parts(cur);
                    t = self.cg.p.types.elem(t).unwrap_or(U8);
                    if !sure {
                        let bad = self.def(format!("icmp uge i64 {i}, {n}"));
                        let sg = self.cg.sgn(e.ty) as u8;
                        self.guard(&bad, format!("@jubo_trap_index(i64 {i}, i64 {n}, i32 {sg}, i32 {line})"));
                    }
                    let ty = self.cg.ty(t);
                    cur = Val::Ptr(self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {i}")));
                }
            }
        }
        cur
    }
    fn to64(&mut self, v: &str, t: Ty) -> String {
        let (b, s) = self.cg.p.types.int(t).unwrap_or((64, true));
        if b == 64 { v.into() } else { self.def(format!("{} i{b} {v} to i64", if s { "sext" } else { "zext nneg" }.replace(" nneg", ""))) }
    }
    fn addr(&mut self, p: &'a Place) -> String { match self.walk_place(p) { Val::Ptr(p) => p, _ => "null".into() } }
    fn read(&mut self, p: &'a Place) -> Val {
        let v = self.walk_place(p);
        match v { Val::Ptr(q) if self.scalar(p.ty) => Val::S(self.load(p.ty, &q)), v => v }
    }

    // ---- expressions ----
    fn sc(&mut self, e: &'a Expr) -> String { match self.ex(e) { Val::S(s) => s, _ => "0".into() } }
    /// Evaluate and place the owned result at `dst`.
    fn into(&mut self, e: &'a Expr, dst: &str) {
        if self.scalar(e.ty) { let v = self.sc(e); self.store(e.ty, &v, dst); return; }
        match &e.k {
            K::Read(p) => { let a = self.addr(p); self.copy_val(e.ty, dst, &a); }
            K::Str(b) => {
                if b.is_empty() { self.set_vec(dst, "null", "0", "0"); return; }
                let s = self.cg.cstr(b);
                let n = b.len().to_string();
                let m = self.def(format!("call ptr @jb.alloc(i64 {n})"));
                self.memcpy(&m, &s, &n);
                self.set_vec(dst, &m, &n, &n);
            }
            K::Move(l) => {
                if let Some(Var::Slot(s)) = self.vars[*l].clone() { self.copy_val(e.ty, dst, &s); self.zero(e.ty, &s); }
            }
            K::Struct(v) => {
                let ty = self.cg.ty(e.ty);
                for (i, x) in v.iter().enumerate() { let q = self.def(format!("getelementptr inbounds {ty}, ptr {dst}, i32 0, i32 {i}")); self.into(x, &q); }
            }
            K::Enum(i, v) => {
                let T::Enum(eid) = self.cg.p.types.list[e.ty] else { return };
                let lt = format!("{{ {} }}", self.cg.fields(&v.iter().map(|x| x.ty).collect::<Vec<_>>()));
                let y;
                if self.cg.p.types.enums[eid].heap {
                    if v.is_empty() { self.o(format!("store ptr inttoptr (i64 {} to ptr), ptr {dst}, !tbaa !21", i + 1)); return; }
                    let m = self.def(format!("call ptr @jb.alloc(i64 {})", self.cg.cell_size(eid, *i)));
                    let off = self.cg.cell_off(eid);
                    if off > 0 { self.o(format!("store i32 {i}, ptr {m}, !tbaa !29")); }
                    y = self.def(format!("getelementptr inbounds i8, ptr {m}, i64 {off}"));
                    for (j, x) in v.iter().enumerate() { let q = self.def(format!("getelementptr inbounds {lt}, ptr {y}, i32 0, i32 {j}")); self.into(x, &q); }
                    self.o(format!("store ptr {m}, ptr {dst}, !tbaa !21"));
                    return;
                }
                self.zero(e.ty, dst);
                self.o(format!("store i32 {i}, ptr {dst}, !tbaa !29"));
                if !v.is_empty() {
                    let ty = self.cg.ty(e.ty);
                    y = self.def(format!("getelementptr inbounds {ty}, ptr {dst}, i32 0, i32 2"));
                    for (j, x) in v.iter().enumerate() { let q = self.def(format!("getelementptr inbounds {lt}, ptr {y}, i32 0, i32 {j}")); self.into(x, &q); }
                }
            }
            K::Arr(v) => {
                if v.is_empty() { self.set_vec(dst, "null", "0", "0"); return; }
                let et = v[0].ty;
                let n = v.len();
                let m = self.def(format!("call ptr @jb.alloc(i64 {})", n as u64 * self.cg.size(et)));
                let ty = self.cg.ty(et);
                for (i, x) in v.iter().enumerate() { let q = self.def(format!("getelementptr inbounds {ty}, ptr {m}, i64 {i}")); self.into(x, &q); }
                let n = n.to_string();
                self.set_vec(dst, &m, &n, &n);
            }
            K::Rep(x, n) => self.rep(x, n, dst, e.line),
            K::Call(f, a) => { self.call(*f, a, Some(dst)); }
            K::Builtin(b, a) => self.build_into(*b, a, e, dst),
            _ => {}
        }
    }
    fn rep(&mut self, x: &'a Expr, n: &'a Expr, dst: &str, line: u32) {
        let et = x.ty;
        let sz = self.cg.size(et);
        let ty = self.cg.ty(et);
        let zero = match &x.k { K::Int(0) | K::Bool(false) => true, K::Float(f) => f.to_bits() == 0, _ => false };
        let mut sv = String::new();
        let mut tmp = String::new();
        if self.scalar(et) { sv = self.sc(x); } else { tmp = self.temp(et); self.into(x, &tmp); self.keep(et, &tmp); }
        let n = self.sc(n);
        let c = self.def(format!("icmp slt i64 {n}, 0"));
        self.guard(&c, format!("@jubo_trap_len(i64 {n}, i32 {line})"));
        let b = self.def(format!("call i64 @jb.bytes(i64 {n}, i64 {sz})"));
        let (go, end) = (self.lbl(), self.lbl());
        self.set_vec(dst, "null", &n, &n);
        let c = self.def(format!("icmp eq i64 {n}, 0"));
        self.o(format!("br i1 {c}, label %{end}, label %{go}"));
        self.start(&go);
        let m = if zero { self.def(format!("call ptr @jubo_zeroed(i64 {b})")) } else { self.def(format!("call ptr @jb.alloc(i64 {b})")) };
        self.o(format!("store ptr {m}, ptr {dst}, !tbaa !21"));
        if !zero {
            let (lp, i, j) = (self.lbl(), self.t(), self.t());
            self.o(format!("br label %{lp}"));
            self.start(&lp);
            self.o(format!("{i} = phi i64 [0, %{go}], [{j}, %{lp}]"));
            let q = self.def(format!("getelementptr inbounds {ty}, ptr {m}, i64 {i}"));
            if self.scalar(et) { self.store(et, &sv, &q); } else if self.copy(et) { self.copy_val(et, &q, &tmp); } else { self.clone_to(et, &q, Val::Ptr(tmp)); }
            self.o(format!("{j} = add nuw nsw i64 {i}, 1"));
            let c = self.def(format!("icmp eq i64 {j}, {n}"));
            self.o(format!("br i1 {c}, label %{end}, label %{lp}"));
        } else { self.o(format!("br label %{end}")); }
        self.start(&end);
    }
    fn clone_to(&mut self, t: Ty, dst: &str, v: Val) {
        if self.cg.is_seq(t) {
            let (d, n) = self.parts(v);
            self.cg.clones.insert(t);
            self.o(format!("call void @clone.{t}(ptr {dst}, ptr {d}, i64 {n})"));
        } else if let Val::Ptr(p) = v {
            if self.copy(t) { self.copy_val(t, dst, &p); } else { self.cg.clones.insert(t); self.o(format!("call void @clone.{t}(ptr {dst}, ptr {p})")); }
        }
    }
    fn call(&mut self, f: usize, args: &'a [Arg], dst: Option<&str>) -> Val {
        let fd = &self.cg.p.fns[f];
        let mut a = vec![];
        if let Some(d) = dst { a.push(format!("ptr sret({}) {d}", self.cg.ty(fd.ret))); }
        for (i, (x, (_, _, t))) in args.iter().zip(&fd.params).enumerate() {
            let seq = self.cg.is_seq(*t) && !self.cg.resizes[f][i];
            match x {
                Arg::Read(e) if self.scalar(*t) => { let v = self.sc(e); a.push(format!("{} {v}", self.cg.rty(*t))); }
                Arg::Own(e) if self.scalar(*t) => { let v = self.sc(e); a.push(format!("{} {v}", self.cg.rty(*t))); }
                Arg::Read(e) => {
                    let v = self.ex(e);
                    if seq { let (d, n) = self.parts(v); a.push(format!("ptr {d}, i64 {n}")); } else if let Val::Ptr(p) = v { a.push(format!("ptr {p}")); }
                }
                Arg::Own(e) => { let p = self.temp(*t); self.into(e, &p); a.push(format!("ptr {p}")); }
                Arg::Mut(p) => {
                    let v = self.walk_place(p);
                    if seq { let (d, n) = self.parts(v); a.push(format!("ptr {d}, i64 {n}")); } else if let Val::Ptr(p) = v { a.push(format!("ptr {p}")); }
                }
            }
        }
        let a = a.join(", ");
        if dst.is_some() || fd.ret == UNIT { self.o(format!("call void @f{f}({a})")); Val::None } else { let t = self.cg.rty(fd.ret); Val::S(self.def(format!("call {t} @f{f}({a})"))) }
    }
    fn ex(&mut self, e: &'a Expr) -> Val {
        if !self.scalar(e.ty) {
            return match &e.k {
                K::Read(p) => self.read(p),
                K::Str(b) => { let s = self.cg.cstr(b); Val::Parts(s, b.len().to_string()) }
                // Borrowed text needs no memory of its own.
                K::Builtin(B::Substr, a) if self.steady(a) => { let (d, n) = self.cut(a, e.line); Val::Parts(d, n) }
                K::Builtin(B::Str, a) if Self::arg_ty(&a[0]) != STR => { let (d, n) = self.text(&a[0]); Val::Parts(d, n) }
                _ => { let p = self.temp(e.ty); self.into(e, &p); self.keep(e.ty, &p); Val::Ptr(p) }
            };
        }
        let line = e.line;
        Val::S(match &e.k {
            K::Int(v) => v.to_string(),
            K::Float(v) => format!("0x{:016X}", v.to_bits()),
            K::Bool(b) => b.to_string(),
            K::Read(p) => return self.read(p),
            K::Bin(op @ (BinOp::LAnd | BinOp::LOr), a, b) => {
                let r = self.slot("i1");
                let x = self.sc(a);
                self.o(format!("store i1 {x}, ptr {r}"));
                let (l, end) = (self.lbl(), self.lbl());
                if *op == BinOp::LAnd { self.o(format!("br i1 {x}, label %{l}, label %{end}")); } else { self.o(format!("br i1 {x}, label %{end}, label %{l}")); }
                self.start(&l);
                let y = self.sc(b);
                self.o(format!("store i1 {y}, ptr {r}"));
                self.o(format!("br label %{end}"));
                self.start(&end);
                self.def(format!("load i1, ptr {r}"))
            }
            K::Bin(op, a, b) if a.ty == STR => {
                let v = self.ex(a);
                let (ad, an) = self.parts(v);
                let v = self.ex(b);
                let (bd, bn) = self.parts(v);
                if matches!(op, BinOp::Eq | BinOp::Ne) {
                    let r = self.slot("i1");
                    let (l, end) = (self.lbl(), self.lbl());
                    let same = self.def(format!("icmp eq i64 {an}, {bn}"));
                    self.o(format!("store i1 false, ptr {r}\n  br i1 {same}, label %{l}, label %{end}"));
                    self.start(&l);
                    let c = self.def(format!("call i1 @jb.same(ptr {ad}, ptr {bd}, i64 {an})"));
                    self.o(format!("store i1 {c}, ptr {r}\n  br label %{end}"));
                    self.start(&end);
                    let v = self.def(format!("load i1, ptr {r}"));
                    if *op == BinOp::Eq { v } else { self.def(format!("xor i1 {v}, true")) }
                } else {
                    let c = self.def(format!("call i32 @jubo_strcmp(ptr {ad}, i64 {an}, ptr {bd}, i64 {bn})"));
                    let p = match op { BinOp::Lt => "slt", BinOp::Le => "sle", BinOp::Gt => "sgt", _ => "sge" };
                    self.def(format!("icmp {p} i32 {c}, 0"))
                }
            }
            K::Bin(op, a, b) => { let x = self.sc(a); let y = self.sc(b); self.arith(*op, a.ty, &x, &y, b.ty, line) }
            K::Un(op, a) => {
                let x = self.sc(a);
                match op {
                    UnOp::Neg if a.ty == F64 => self.def(format!("fneg double {x}")),
                    UnOp::Neg => self.arith(BinOp::Sub, a.ty, "0", &x, a.ty, line),
                    UnOp::Not => self.def(format!("xor i1 {x}, true")),
                    UnOp::BitNot => { let t = self.cg.ty(a.ty); self.def(format!("xor {t} {x}, -1")) }
                }
            }
            K::Cast(a) => self.cast(a, e.ty, line),
            K::Call(f, a) => return self.call(*f, a, None),
            K::Builtin(b, a) => return self.builtin(*b, a, e),
            _ => "0".into(),
        })
    }
    fn arith(&mut self, op: BinOp, t: Ty, a: &str, b: &str, bt: Ty, line: u32) -> String {
        use BinOp::*;
        if t == F64 {
            let k = match op { Add => "fadd", Sub => "fsub", Mul => "fmul", Div => "fdiv", Eq => "fcmp oeq", Ne => "fcmp une", Lt => "fcmp olt", Le => "fcmp ole", Gt => "fcmp ogt", _ => "fcmp oge" };
            return self.def(format!("{k} double {a}, {b}"));
        }
        let ty = self.cg.rty(t);
        let (bits, sg) = self.cg.p.types.int(t).unwrap_or((1, false));
        let k = match op {
            Eq => "icmp eq", Ne => "icmp ne",
            Lt => if sg { "icmp slt" } else { "icmp ult" }, Le => if sg { "icmp sle" } else { "icmp ule" },
            Gt => if sg { "icmp sgt" } else { "icmp ugt" }, Ge => if sg { "icmp sge" } else { "icmp uge" },
            And => "and", Or => "or", Xor => "xor", AddW => "add", SubW => "sub", MulW => "mul",
            _ => "",
        };
        if !k.is_empty() { return self.def(format!("{k} {ty} {a}, {b}")); }
        match op {
            Add | Sub | Mul => {
                let n = match op { Add => "add", Sub => "sub", _ => "mul" };
                if self.sure { return self.def(format!("{n} {} {ty} {a}, {b}", if sg { "nsw" } else { "nuw" })); }
                if self.fast.as_ref().map_or(false, |f| f.late) { return self.arith_late(op, bits, sg, a, b, line); }
                let r = self.def(format!("call {{{ty}, i1}} @llvm.{}{n}.with.overflow.{ty}({ty} {a}, {ty} {b})", if sg { 's' } else { 'u' }));
                let o = self.def(format!("extractvalue {{{ty}, i1}} {r}, 1"));
                self.guard(&o, format!("@jubo_trap_overflow(i32 {line})"));
                self.def(format!("extractvalue {{{ty}, i1}} {r}, 0"))
            }
            Div | Rem => {
                let z = self.def(format!("icmp eq {ty} {b}, 0"));
                self.guard(&z, format!("@jubo_trap_div0(i32 {line})"));
                if sg {
                    let m = self.def(format!("icmp eq {ty} {b}, -1"));
                    let n = self.def(format!("icmp eq {ty} {a}, {}", int_range(bits, true).0));
                    let x = self.def(format!("and i1 {m}, {n}"));
                    self.guard(&x, format!("@jubo_trap_overflow(i32 {line})"));
                }
                self.def(format!("{}{} {ty} {a}, {b}", if sg { 's' } else { 'u' }, if op == Div { "div" } else { "rem" }))
            }
            _ => {
                let (bb, bs) = self.cg.p.types.int(bt).unwrap_or((64, true));
                let w = self.to64(b, bt);
                let _ = bb;
                let c = self.def(format!("icmp uge i64 {w}, {bits}"));
                self.guard(&c, format!("@jubo_trap_shift(i64 {w}, i32 {}, i32 {bits}, i32 {line})", bs as u8));
                let s = if bits == 64 { w } else { self.def(format!("trunc i64 {w} to {ty}")) };
                self.def(format!("{} {ty} {a}, {s}", if op == Shl { "shl" } else if sg { "ashr" } else { "lshr" }))
            }
        }
    }
    /// Wrapping arithmetic that records overflow in the sign bit of a note, for SIMD.
    fn arith_late(&mut self, op: BinOp, bits: u8, sg: bool, a: &str, b: &str, line: u32) -> String {
        let ty = format!("i{bits}");
        let (r, o);
        // Written with plain bit operations: comparisons here stop LLVM from seeing one
        // running OR, and then it gives up on SIMD.
        match (op, b.parse::<i128>()) {
            (BinOp::Mul, Ok(1)) => return a.into(),
            (BinOp::Mul, Ok(c)) if c > 0 => {
                r = self.def(format!("mul {ty} {a}, {b}"));
                let (lo, hi) = int_range(bits, sg);
                let x = self.def(format!("sub {ty} {}, {a}", hi / c));
                let y = if sg { self.def(format!("sub {ty} {a}, {}", lo / c)) } else { a.to_string() };
                o = self.def(format!("or {ty} {x}, {y}"));
            }
            (BinOp::Mul, _) => {
                let (x, w) = (if sg { "sext" } else { "zext" }, bits as u32 * 2);
                let p = self.def(format!("{x} {ty} {a} to i{w}"));
                let q = self.def(format!("{x} {ty} {b} to i{w}"));
                let m = self.def(format!("mul i{w} {p}, {q}"));
                r = self.def(format!("trunc i{w} {m} to {ty}"));
                let h = self.def(format!("lshr i{w} {m}, {bits}"));
                let mut h = self.def(format!("trunc i{w} {h} to {ty}"));
                if sg { let s = self.def(format!("ashr {ty} {r}, {}", bits - 1)); h = self.def(format!("xor {ty} {h}, {s}")); }
                let n = self.def(format!("sub {ty} 0, {h}"));
                o = self.def(format!("or {ty} {h}, {n}"));
            }
            (_, _) => {
                let add = op == BinOp::Add;
                r = self.def(format!("{} {ty} {a}, {b}", if add { "add" } else { "sub" }));
                if sg {
                    let x = self.def(format!("xor {ty} {a}, {r}"));
                    let y = if add { self.def(format!("xor {ty} {b}, {r}")) } else { self.def(format!("xor {ty} {a}, {b}")) };
                    o = self.def(format!("and {ty} {x}, {y}"));
                } else {
                    // Carry out of the top bit, or borrow into it.
                    let (p, q) = if add { (a.to_string(), self.def(format!("xor {ty} {r}, -1"))) } else { (self.def(format!("xor {ty} {a}, -1")), r.clone()) };
                    let x = self.def(format!("and {ty} {p}, {b}"));
                    let y = self.def(format!("or {ty} {p}, {b}"));
                    let y = self.def(format!("and {ty} {y}, {q}"));
                    o = self.def(format!("or {ty} {x}, {y}"));
                }
            }
        }
        let s = match self.late.get(&(line, bits)) { Some(s) => s.clone(), None => { let s = self.slot(&ty); self.late.insert((line, bits), s.clone()); s } };
        let v = self.def(format!("load {ty}, ptr {s}"));
        let v = self.def(format!("or {ty} {v}, {o}"));
        self.o(format!("store {ty} {v}, ptr {s}"));
        r
    }
    fn cast(&mut self, a: &'a Expr, t: Ty, line: u32) -> String {
        let x = self.sc(a);
        let (from, to) = (self.cg.p.types.int(a.ty), self.cg.p.types.int(t));
        let ty = self.cg.ty(t);
        match (from, to) {
            _ if a.ty == t => x,
            (None, Some(_)) if a.ty == BOOL => self.def(format!("zext i1 {x} to {ty}")),
            (Some((b, s)), None) => self.def(format!("{} i{b} {x} to double", if s { "sitofp" } else { "uitofp" })),
            (Some((fb, fs)), Some((tb, ts))) => {
                let w = self.to64(&x, a.ty);
                let (lo, hi) = int_range(tb, ts);
                let (flo, fhi) = int_range(fb, fs);
                if flo < lo || fhi > hi {
                    // Compare in 64 bits with the source's signedness.
                    let mut bad = "false".to_string();
                    if flo < lo { bad = self.def(format!("icmp slt i64 {w}, {lo}")); }
                    if fhi > hi {
                        let h = self.def(format!("icmp {} i64 {w}, {hi}", if fs { "sgt" } else { "ugt" }));
                        bad = if flo < lo { self.def(format!("or i1 {bad}, {h}")) } else { h };
                    }
                    let n = self.type_name(t);
                    self.guard(&bad, format!("@jubo_trap_cast(i64 {w}, i32 {}, ptr {n}, i32 {line})", fs as u8));
                }
                if tb == 64 { w } else { self.def(format!("trunc i64 {w} to {ty}")) }
            }
            (None, Some((b, s))) => {
                let v = self.def(format!("call double @llvm.trunc.f64(double {x})"));
                let (lo, hi) = int_range(b, s);
                let c1 = self.def(format!("fcmp oge double {v}, 0x{:016X}", (lo as f64).to_bits()));
                let c2 = self.def(format!("fcmp olt double {v}, 0x{:016X}", ((hi + 1) as f64).to_bits()));
                let ok = self.def(format!("and i1 {c1}, {c2}"));
                let (l, k) = (self.lbl(), self.lbl());
                self.o(format!("br i1 {ok}, label %{k}, label %{l}"));
                let n = format!(": {}에 안 들어감", self.cg.p.types.name(t));
                let sp = self.cg.cstr(n.as_bytes());
                let (buf, m, q, r) = (self.slot("[96 x i8]"), self.t(), self.t(), self.t());
                w!(self.tail, "{l}:\n  {m} = call i64 @jubo_fmt_f64(ptr {buf}, double {x})\n  {q} = getelementptr i8, ptr {buf}, i64 {m}\n  call void @llvm.memcpy.p0.p0.i64(ptr {q}, ptr {sp}, i64 {}, i1 false)\n  {r} = add i64 {m}, {}\n  call void @jubo_trap_msg(ptr {buf}, i64 {r}, i32 {line})\n  unreachable", n.len(), n.len());
                self.start(&k);
                self.def(format!("{} double {v} to {ty}", if s { "fptosi" } else { "fptoui" }))
            }
            _ => x,
        }
    }
    fn type_name(&mut self, t: Ty) -> String { let mut n = self.cg.p.types.name(t).into_bytes(); n.push(0); self.cg.cstr(&n) }

    /// Where a cut of a text starts, and its length.
    fn cut(&mut self, args: &'a [Arg], line: u32) -> (String, String) {
        let (d, n) = self.arg_parts(&args[0]);
        let a = self.arg_sc(&args[1]);
        let z = self.arg_sc(&args[2]);
        let c1 = self.def(format!("icmp ugt i64 {z}, {n}"));
        let c2 = self.def(format!("icmp ugt i64 {a}, {z}"));
        let c = self.def(format!("or i1 {c1}, {c2}"));
        self.guard(&c, format!("@jubo_trap_substr(i64 {a}, i64 {z}, i64 {n}, i32 {line})"));
        let k = self.def(format!("sub nuw nsw i64 {z}, {a}"));
        (self.def(format!("getelementptr inbounds i8, ptr {d}, i64 {a}")), k)
    }
    /// Is the text being cut left alone by the rest of this statement?
    fn steady(&self, args: &[Arg]) -> bool {
        let Arg::Read(Expr { k: K::Read(p), .. }) = &args[0] else { return matches!(&args[0], Arg::Read(_)) };
        let mut ok = true;
        let mut see = |e: &Expr| match &e.k {
            K::Move(l) if *l == p.base => ok = false,
            K::Call(_, a) | K::Builtin(_, a) if a.iter().any(|x| matches!(x, Arg::Mut(q) if q.base == p.base)) => ok = false,
            _ => {}
        };
        match self.cur {
            Some(S::Let(_, e) | S::Expr(e) | S::Return(Some(e)) | S::If(e, ..) | S::While(e, _)) => crate::check::walk_expr(e, &mut see),
            Some(S::For { lo, hi, .. }) => { crate::check::walk_expr(lo, &mut see); crate::check::walk_expr(hi, &mut see); }
            Some(s @ S::Assign(q, ..)) if q.base != p.base => crate::check::walk_exprs(std::slice::from_ref(s), &mut see),
            _ => return false,
        }
        ok
    }
    fn arg_ex(&mut self, a: &'a Arg) -> Val { match a { Arg::Read(e) | Arg::Own(e) => self.ex(e), Arg::Mut(p) => self.walk_place(p) } }
    fn arg_sc(&mut self, a: &'a Arg) -> String { match self.arg_ex(a) { Val::S(s) => s, _ => "0".into() } }
    fn arg_parts(&mut self, a: &'a Arg) -> (String, String) { let v = self.arg_ex(a); self.parts(v) }
    fn arg_ty(a: &Arg) -> Ty { match a { Arg::Read(e) | Arg::Own(e) => e.ty, Arg::Mut(p) => p.ty } }
    /// Text of a printable value, as bytes.
    fn text(&mut self, a: &'a Arg) -> (String, String) {
        let t = Self::arg_ty(a);
        if t == STR { return self.arg_parts(a); }
        let v = self.arg_sc(a);
        let buf = self.slot("[40 x i8]");
        let n = match self.cg.p.types.int(t) {
            Some((_, s)) => { let x = self.to64(&v, t); self.def(format!("call i64 @jubo_fmt_{}64(ptr {buf}, i64 {x})", if s { 'i' } else { 'u' })) }
            None if t == BOOL => { let x = self.def(format!("zext i1 {v} to i32")); self.def(format!("call i64 @jubo_fmt_bool(ptr {buf}, i32 {x})")) }
            None => self.def(format!("call i64 @jubo_fmt_f64(ptr {buf}, double {v})")),
        };
        (buf, n)
    }
    /// Make room for `n` more elements; returns the data pointer and old length.
    fn room(&mut self, p: &str, n: &str, sz: u64) -> (String, String, String) {
        let lp = self.vf(p, 1);
        let len = self.def(format!("load i64, ptr {lp}, !tbaa !21, !range !1"));
        let cp = self.vf(p, 2);
        let cap = self.def(format!("load i64, ptr {cp}, !tbaa !21, !range !1"));
        let need = self.def(format!("add nuw nsw i64 {len}, {n}"));
        let full = self.def(format!("icmp ugt i64 {need}, {cap}"));
        let (g, k) = (self.lbl(), self.lbl());
        self.o(format!("br i1 {full}, label %{g}, label %{k}, !prof !0"));
        self.start(&g);
        self.o(format!("call void @jubo_grow(ptr {p}, i64 {need}, i64 {sz})\n  br label %{k}"));
        self.start(&k);
        let d = self.def(format!("load ptr, ptr {p}, !tbaa !21"));
        (d, len, need)
    }
    fn builtin(&mut self, b: B, args: &'a [Arg], e: &'a Expr) -> Val {
        let line = e.line;
        match b {
            B::Write => {
                // All pieces are evaluated before any is printed.
                let ps: Vec<_> = args.iter().map(|a| self.text(a)).collect();
                for (d, n) in ps { self.o(format!("call void @jubo_out(ptr {d}, i64 {n})")); }
                Val::None
            }
            B::Hash => {
                let t = Self::arg_ty(&args[0]);
                if t == STR { let (d, n) = self.arg_parts(&args[0]); return Val::S(self.def(format!("call i64 @jb.hash(ptr {d}, i64 {n})"))); }
                let v = self.arg_sc(&args[0]);
                let v = if t == BOOL { self.def(format!("zext i1 {v} to i64")) } else { self.to64(&v, t) };
                let h = self.def(format!("mul i64 {v}, {}", 0x9E37_79B9_7F4A_7C15u64 as i64));
                let s = self.def(format!("lshr i64 {h}, 32"));
                let h = self.def(format!("xor i64 {h}, {s}"));
                Val::S(self.def(format!("mul i64 {h}, {}", 0xD6E8_FEB8_6659_FD93u64 as i64)))
            }
            B::Len => { let (_, n) = self.arg_parts(&args[0]); Val::S(n) }
            B::Push => {
                let et = Self::arg_ty(&args[1]);
                let sz = self.cg.size(et);
                let ty = self.cg.ty(et);
                let Arg::Own(x) = &args[1] else { return Val::None };
                let Val::Ptr(p) = self.arg_ex(&args[0]) else { return Val::None };
                let (mut v, mut tmp) = (String::new(), String::new());
                if self.scalar(et) { v = self.sc(x); } else { tmp = self.temp(et); self.into(x, &tmp); }
                let (d, len, need) = self.room(&p, "1", sz);
                let q = self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {len}"));
                if self.scalar(et) { self.store(et, &v, &q); } else { self.copy_val(et, &q, &tmp); }
                let lp = self.vf(&p, 1);
                self.o(format!("store i64 {need}, ptr {lp}, !tbaa !21"));
                Val::None
            }
            B::Append => {
                let t = Self::arg_ty(&args[0]);
                let sz = self.cg.size(self.cg.p.types.elem(t).unwrap_or(U8));
                let ty = self.cg.ty(self.cg.p.types.elem(t).unwrap_or(U8));
                let Val::Ptr(p) = self.arg_ex(&args[0]) else { return Val::None };
                let (s, n) = self.arg_parts(&args[1]);
                let (d, len, need) = self.room(&p, &n, sz);
                let q = self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {len}"));
                let bytes = self.def(format!("mul nuw nsw i64 {n}, {sz}"));
                self.memcpy(&q, &s, &bytes);
                let lp = self.vf(&p, 1);
                self.o(format!("store i64 {need}, ptr {lp}, !tbaa !21"));
                Val::None
            }
            B::Pop => { let q = self.pop(&args[0], line); Val::S(self.load(e.ty, &q)) }
            B::Clear | B::Truncate => {
                let t = Self::arg_ty(&args[0]);
                let et = self.cg.p.types.elem(t).unwrap_or(U8);
                let Val::Ptr(p) = self.arg_ex(&args[0]) else { return Val::None };
                let k = if b == B::Clear { "0".to_string() } else { self.arg_sc(&args[1]) };
                let c = self.def(format!("icmp slt i64 {k}, 0"));
                self.guard(&c, format!("@jubo_trap_len(i64 {k}, i32 {line})"));
                let (d, n) = self.load_parts(&p);
                let c = self.def(format!("icmp slt i64 {k}, {n}"));
                let (go, end) = (self.lbl(), self.lbl());
                self.o(format!("br i1 {c}, label %{go}, label %{end}"));
                self.start(&go);
                if !self.copy(et) {
                    let (lp, nx, i, j) = (self.lbl(), self.lbl(), self.t(), self.t());
                    self.o(format!("br label %{lp}"));
                    self.start(&lp);
                    self.o(format!("{i} = phi i64 [{k}, %{go}], [{j}, %{lp}]"));
                    let ty = self.cg.ty(et);
                    let q = self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {i}"));
                    self.drop_at(et, &q);
                    self.o(format!("{j} = add nuw nsw i64 {i}, 1"));
                    let c = self.def(format!("icmp eq i64 {j}, {n}"));
                    self.o(format!("br i1 {c}, label %{nx}, label %{lp}"));
                    self.start(&nx);
                }
                let lp = self.vf(&p, 1);
                self.o(format!("store i64 {k}, ptr {lp}, !tbaa !21\n  br label %{end}"));
                self.start(&end);
                Val::None
            }
            B::Swap => {
                let et = self.cg.p.types.elem(Self::arg_ty(&args[0])).unwrap_or(U8);
                let v = self.arg_ex(&args[0]);
                let i = self.arg_sc(&args[1]);
                let j = self.arg_sc(&args[2]);
                let (d, n) = self.parts(v);
                for k in [&i, &j] { let c = self.def(format!("icmp uge i64 {k}, {n}")); self.guard(&c, format!("@jubo_trap_index(i64 {k}, i64 {n}, i32 1, i32 {line})")); }
                let ty = self.cg.ty(et);
                let p = self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {i}"));
                let q = self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {j}"));
                if self.scalar(et) {
                    let a = self.load(et, &p);
                    let b = self.load(et, &q);
                    self.store(et, &b, &p);
                    self.store(et, &a, &q);
                } else {
                    let (a, b) = (self.temp(et), self.temp(et));
                    self.copy_val(et, &a, &p);
                    self.copy_val(et, &b, &q);
                    self.copy_val(et, &p, &b);
                    self.copy_val(et, &q, &a);
                }
                Val::None
            }
            B::Clone => Val::S(self.arg_sc(&args[0])),
            B::Sum => {
                let t = self.cg.p.types.elem(Self::arg_ty(&args[0])).unwrap_or(I64);
                let (d, n) = self.arg_parts(&args[0]);
                let (name, r) = (self.cg.p.types.name(t), if t == F64 { "double" } else { "i64" });
                Val::S(self.def(format!("call {r} @jubo_sum_{name}(ptr {d}, i64 {n}, i32 {line})")))
            }
            B::Sqrt | B::Sin | B::Cos | B::Exp | B::Ln | B::Floor | B::Ceil => {
                let n = match b { B::Sqrt => "sqrt", B::Sin => "sin", B::Cos => "cos", B::Exp => "exp", B::Ln => "log", B::Floor => "floor", _ => "ceil" };
                let x = self.arg_sc(&args[0]);
                Val::S(self.def(format!("call double @llvm.{n}.f64(double {x})")))
            }
            B::Pow => { let x = self.arg_sc(&args[0]); let y = self.arg_sc(&args[1]); Val::S(self.def(format!("call double @llvm.pow.f64(double {x}, double {y})"))) }
            B::Abs => {
                let x = self.arg_sc(&args[0]);
                if e.ty == F64 { return Val::S(self.def(format!("call double @llvm.fabs.f64(double {x})"))); }
                let Some((bits, true)) = self.cg.p.types.int(e.ty) else { return Val::S(x) };
                let ty = self.cg.ty(e.ty);
                let c = self.def(format!("icmp eq {ty} {x}, {}", int_range(bits, true).0));
                self.guard(&c, format!("@jubo_trap_overflow(i32 {line})"));
                let n = self.def(format!("sub nsw {ty} 0, {x}"));
                let c = self.def(format!("icmp slt {ty} {x}, 0"));
                Val::S(self.def(format!("select i1 {c}, {ty} {n}, {ty} {x}")))
            }
            B::Min | B::Max => {
                let x = self.arg_sc(&args[0]);
                let y = self.arg_sc(&args[1]);
                let c = self.arith(if b == B::Min { BinOp::Lt } else { BinOp::Gt }, e.ty, &x, &y, e.ty, line);
                let ty = self.cg.ty(e.ty);
                Val::S(self.def(format!("select i1 {c}, {ty} {x}, {ty} {y}")))
            }
            B::Assert => {
                let c = self.arg_sc(&args[0]);
                let (d, n) = self.arg_parts(&args[1]);
                let c = self.def(format!("xor i1 {c}, true"));
                self.guard(&c, format!("@jubo_trap_msg(ptr {d}, i64 {n}, i32 {line})"));
                Val::None
            }
            B::Fail => {
                let (d, n) = self.arg_parts(&args[0]);
                self.o(format!("call void @jubo_trap_msg(ptr {d}, i64 {n}, i32 {line})"));
                // Code after this never runs, but later cleanup still needs a block.
                Val::None
            }
            B::WriteFile => {
                let (d, n) = self.arg_parts(&args[0]);
                let (x, k) = self.arg_parts(&args[1]);
                self.o(format!("call void @jubo_write_file(ptr {d}, i64 {n}, ptr {x}, i64 {k}, i32 {line})"));
                Val::None
            }
            B::Clock => Val::S(self.def("call double @jubo_clock()")),
            B::Now => Val::S(self.def("call i64 @jubo_now()")),
            B::ListDir | B::TryRead | B::Env => {
                let f = match b { B::ListDir => "list_dir", B::TryRead => "try_read", _ => "env" };
                let (d, n) = self.arg_parts(&args[0]);
                let Val::Ptr(out) = self.arg_ex(&args[1]) else { return Val::None };
                let r = self.def(format!("call i32 @jubo_{f}(ptr {d}, i64 {n}, ptr {out})"));
                Val::S(self.def(format!("icmp ne i32 {r}, 0")))
            }
            B::Exists | B::Open => {
                let (d, n) = self.arg_parts(&args[0]);
                let r = self.def(format!("call i32 @jubo_{}(ptr {d}, i64 {n})", if b == B::Exists { "exists" } else { "open" }));
                Val::S(self.def(format!("icmp ne i32 {r}, 0")))
            }
            B::Run => {
                let (f, fl) = self.arg_parts(&args[0]);
                let (a, n) = self.arg_parts(&args[1]);
                let (d, dl) = self.arg_parts(&args[2]);
                let r = self.def(format!("call i32 @jubo_run(ptr {f}, i64 {fl}, ptr {a}, i64 {n}, ptr {d}, i64 {dl})"));
                Val::S(self.def(format!("icmp ne i32 {r}, 0")))
            }
            B::ParseInt | B::ParseFloat => {
                let (d, n) = self.arg_parts(&args[0]);
                let (r, f) = if b == B::ParseInt { ("i64", "int") } else { ("double", "float") };
                Val::S(self.def(format!("call {r} @jubo_parse_{f}(ptr {d}, i64 {n}, i32 {line})")))
            }
            _ => Val::None,
        }
    }
    fn pop(&mut self, a: &'a Arg, line: u32) -> String {
        let et = self.cg.p.types.elem(Self::arg_ty(a)).unwrap_or(U8);
        let Val::Ptr(p) = self.arg_ex(a) else { return "null".into() };
        let (d, n) = self.load_parts(&p);
        let c = self.def(format!("icmp eq i64 {n}, 0"));
        self.guard(&c, format!("@jubo_trap_pop(i32 {line})"));
        let m = self.def(format!("add nsw i64 {n}, -1"));
        let lp = self.vf(&p, 1);
        self.o(format!("store i64 {m}, ptr {lp}, !tbaa !21"));
        let ty = self.cg.ty(et);
        self.def(format!("getelementptr inbounds {ty}, ptr {d}, i64 {m}"))
    }
    /// Built-ins that produce text, arrays or other aggregates.
    fn build_into(&mut self, b: B, args: &'a [Arg], e: &'a Expr, dst: &str) {
        let line = e.line;
        match b {
            B::Concat | B::Str => {
                let ps: Vec<_> = args.iter().map(|a| self.text(a)).collect();
                let mut n = "0".to_string();
                for (_, k) in &ps { n = self.def(format!("add nuw nsw i64 {n}, {k}")); }
                // Never empty, so that a capacity of zero always means "no block".
                let c = self.def(format!("call i64 @llvm.umax.i64(i64 {n}, i64 1)"));
                let m = self.def(format!("call ptr @jb.alloc(i64 {c})"));
                let mut at = "0".to_string();
                for (d, k) in &ps {
                    let q = self.def(format!("getelementptr inbounds i8, ptr {m}, i64 {at}"));
                    self.memcpy(&q, d, k);
                    at = self.def(format!("add nuw nsw i64 {at}, {k}"));
                }
                self.set_vec(dst, &m, &n, &c);
            }
            B::Substr => { let (d, n) = self.cut(args, line); self.clone_to(STR, dst, Val::Parts(d, n)); }
            B::Clone => { let v = self.arg_ex(&args[0]); self.clone_to(e.ty, dst, v); }
            B::Pop => { let q = self.pop(&args[0], line); self.copy_val(e.ty, dst, &q); }
            B::Args => self.o(format!("call void @jubo_args(ptr {dst})")),
            B::Input => self.o(format!("call void @jubo_input(ptr {dst})")),
            B::ReadFile => { let (d, n) = self.arg_parts(&args[0]); self.o(format!("call void @jubo_read_file(ptr {dst}, ptr {d}, i64 {n}, i32 {line})")); }
            _ => {}
        }
    }
}

fn has_break(b: &[S]) -> bool {
    b.iter().any(|s| match s {
        S::Break => true,
        S::If(_, a, b) => has_break(a) || has_break(b),
        S::Match(_, arms) => arms.iter().any(|a| has_break(&a.2)),
        S::Block(b) => has_break(b),
        _ => false,
    })
}
