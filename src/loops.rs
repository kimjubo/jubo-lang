//! Which loops can have their safety checks done once, before the loop starts.
//!
//! An index that grows by a fixed step is in range for the whole loop if it is in range on
//! the first and last iteration. So the compiler tests both ends; if they pass, it runs a
//! copy of the loop without those checks, and otherwise the ordinary checked loop. What the
//! program does, including where it stops, stays the same.
use crate::ast::{BinOp, UnOp};
use crate::hir::*;
use std::collections::{BTreeMap, HashSet};

/// What can still stop the program inside the fast copy.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Risk { None, /** Only overflow, which can be noted and reported after the loop. */ Late, Hard }

pub struct Plan {
    pub affine: HashSet<Local>,
    pub assigned: HashSet<Local>,
    /// Declared inside the body, so different on every pass.
    pub inner: HashSet<Local>,
    pub var: Local,
    /// Totals that cannot overflow if the loop is short enough: largest step per iteration.
    pub totals: BTreeMap<Local, u64>,
    pub late: bool,
}

struct Scan<'a> { t: &'a Types, f: &'a Func, p: Plan, risk: Risk, stores: bool, scalars: bool, varying: bool }

const fn lit(e: &Expr) -> Option<i128> { if let K::Int(v) = e.k { Some(v) } else { None } }

impl Plan {
    /// Some(true) if `e` changes with the loop variable by a fixed step, Some(false) if constant.
    pub fn linear(&self, e: &Expr) -> Option<bool> {
        if e.ty != I64 { return None; }
        match &e.k {
            K::Int(_) => Some(false),
            K::Read(p) if p.proj.is_empty() && (p.base == self.var || self.affine.contains(&p.base)) => Some(true),
            K::Read(p) if self.fixed(p) => Some(false),
            K::Builtin(B::Len, a) => match a.first() { Some(Arg::Read(Expr { k: K::Read(p), .. })) if p.proj.iter().all(|x| matches!(x, Proj::Field(_))) => Some(false), _ => None },
            K::Bin(BinOp::Add | BinOp::Sub, a, b) => Some(self.linear(a)? | self.linear(b)?),
            K::Bin(BinOp::Mul, a, b) => match (self.linear(a)?, self.linear(b)?) { (true, true) => None, (x, y) => Some(x | y) },
            _ => None,
        }
    }
    fn fixed(&self, p: &Place) -> bool { !self.assigned.contains(&p.base) && !self.inner.contains(&p.base) && p.proj.iter().all(|x| matches!(x, Proj::Field(_))) }
    /// For each index in a place: can its range check be dropped in the fast copy?
    pub fn dropped(&self, p: &Place) -> Vec<bool> {
        let mut varied = false;
        p.proj.iter().filter_map(|x| if let Proj::Index(e, _) = x { Some(e) } else { None }).map(|e| {
            let l = self.linear(e);
            // Rows of different lengths: only the first varying index is covered by both ends.
            let ok = l.is_some() && !varied;
            varied |= l != Some(false);
            ok
        }).collect()
    }
}

fn collect(b: &[S], inner: &mut HashSet<Local>, asg: &mut HashSet<Local>) -> bool {
    b.iter().all(|s| match s {
        S::Let(l, _) => { inner.insert(*l); true }
        S::Assign(p, ..) => { asg.insert(p.base); true }
        S::If(_, a, b) => collect(a, inner, asg) && collect(b, inner, asg),
        S::Block(a) => collect(a, inner, asg),
        _ => false,
    })
}

/// Largest absolute value `e` can have, going by types alone.
fn bound(t: &Types, e: &Expr) -> u64 {
    const BIG: u64 = u64::MAX;
    match &e.k {
        K::Int(v) => u64::try_from(v.unsigned_abs()).unwrap_or(BIG),
        K::Cast(a) => match t.int(a.ty) { Some((b, _)) if b <= 32 => 1 << b, _ if a.ty == BOOL => 1, _ => BIG },
        K::Bin(BinOp::Mul, a, b) => bound(t, a).saturating_mul(bound(t, b)),
        K::Bin(BinOp::Add | BinOp::Sub, a, b) => bound(t, a).saturating_add(bound(t, b)),
        _ => BIG,
    }
}

pub fn plan(t: &Types, f: &Func, var: Local, body: &[S]) -> Option<Plan> {
    if f.locals[var].ty != I64 { return None; }
    let (mut inner, mut assigned) = (HashSet::new(), HashSet::new());
    if !collect(body, &mut inner, &mut assigned) { return None; }
    let mut s = Scan { t, f, p: Plan { affine: HashSet::new(), assigned, inner, var, totals: BTreeMap::new(), late: false }, risk: Risk::None, stores: false, scalars: false, varying: false };
    s.totals(body);
    if !s.block(body) || !s.varying { return None; }
    s.p.late = s.risk == Risk::Late && s.stores && !s.scalars;
    Some(s.p)
}

impl<'a> Scan<'a> {
    /// Find outer totals only ever changed by `x += small` or `x -= small`.
    fn totals(&mut self, b: &[S]) {
        fn go(t: &Types, b: &[S], m: &mut BTreeMap<Local, u64>, bad: &mut HashSet<Local>) {
            for s in b {
                match s {
                    S::Assign(p, op, e, _) if p.proj.is_empty() => {
                        let b = bound(t, e);
                        if p.ty == I64 && matches!(op, Some(BinOp::Add | BinOp::Sub)) && b <= 1 << 48 { let x = m.entry(p.base).or_insert(0); *x = x.saturating_add(b); } else { bad.insert(p.base); }
                    }
                    S::If(_, a, b) => { go(t, a, m, bad); go(t, b, m, bad); }
                    S::Block(a) => go(t, a, m, bad),
                    _ => {}
                }
            }
        }
        let mut bad = self.p.inner.clone();
        let mut m = BTreeMap::new();
        go(self.t, b, &mut m, &mut bad);
        m.retain(|k, v| !bad.contains(k) && *v <= 1 << 50);
        self.p.totals = m;
    }
    fn block(&mut self, b: &[S]) -> bool {
        b.iter().all(|s| match s {
            S::Let(l, e) => {
                if !self.t.scalar(e.ty) { return false; }
                if self.p.linear(e).is_some() && !self.p.assigned.contains(l) { self.p.affine.insert(*l); return true; }
                self.expr(e)
            }
            S::Assign(p, op, e, _) => {
                if !self.t.scalar(p.ty) || !self.expr(e) { return false; }
                if p.proj.is_empty() {
                    if self.p.totals.contains_key(&p.base) { return true; }
                    if !self.p.inner.contains(&p.base) { self.scalars = true; }
                } else { self.stores = true; }
                if let Some(o) = op { self.op(*o, p.ty, e); }
                self.place(p)
            }
            S::If(c, a, b) => self.expr(c) && self.block(a) && self.block(b),
            S::Block(a) => self.block(a),
            _ => false,
        })
    }
    fn hit(&mut self, r: Risk) { self.risk = self.risk.max(r); }
    fn op(&mut self, o: BinOp, t: Ty, b: &Expr) {
        let Some((bits, sg)) = self.t.int(t) else { return };
        let c = lit(b);
        self.hit(match o {
            BinOp::Add | BinOp::Sub => Risk::Late,
            BinOp::Mul if bits <= 32 || c.map_or(false, |c| c > 0) => Risk::Late,
            BinOp::Mul => Risk::Hard,
            BinOp::Div | BinOp::Rem => if c.map_or(false, |c| c != 0 && !(sg && c == -1)) { Risk::None } else { Risk::Hard },
            BinOp::Shl | BinOp::Shr => if c.map_or(false, |c| c >= 0 && c < bits as i128) { Risk::None } else { Risk::Hard },
            _ => Risk::None,
        });
    }
    fn place(&mut self, p: &Place) -> bool {
        // Text and arrays inside must stay put, which holds because only scalars are assigned.
        let d = self.p.dropped(p);
        let mut it = d.iter();
        for x in &p.proj {
            if let Proj::Key(..) = x { return false; }
            if let Proj::Index(e, _) = x {
                if it.next() == Some(&true) { self.varying |= self.p.linear(e) == Some(true); } else { self.hit(Risk::Hard); if !self.expr(e) { return false; } }
            }
        }
        let _ = self.f;
        true
    }
    fn expr(&mut self, e: &Expr) -> bool {
        match &e.k {
            K::Int(_) | K::Float(_) | K::Bool(_) => true,
            K::Read(p) => self.place(p),
            K::Bin(o, a, b) => {
                if !self.t.scalar(a.ty) { return false; }
                if !self.expr(a) || !self.expr(b) { return false; }
                self.op(*o, a.ty, b);
                true
            }
            K::Un(o, a) => { if *o == UnOp::Neg && a.ty != F64 { self.hit(Risk::Late); } self.expr(a) }
            K::Cast(a) => {
                let safe = match (self.t.int(a.ty), self.t.int(e.ty)) {
                    (Some((fb, fs)), Some((tb, ts))) => { let (x, y) = (int_range(fb, fs), int_range(tb, ts)); x.0 >= y.0 && x.1 <= y.1 }
                    (None, Some(_)) => a.ty == BOOL,
                    _ => true,
                };
                if !safe { self.hit(Risk::Hard); }
                self.expr(a)
            }
            K::Builtin(B::Sqrt | B::Floor | B::Ceil | B::Min | B::Max, a) => a.iter().all(|a| matches!(a, Arg::Read(e) if self.expr(e))),
            K::Builtin(B::Abs, a) => { if e.ty != F64 { self.hit(Risk::Hard); } a.iter().all(|a| matches!(a, Arg::Read(e) if self.expr(e))) }
            K::Builtin(B::Len, _) => self.p.linear(e).is_some(),
            _ => false,
        }
    }
}
