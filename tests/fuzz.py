#!/usr/bin/env python3
"""Random Jubo programs: native code must agree with the reference interpreter.

usage: fuzz.py JUBO COUNT [SEED] [--asan] [--kernels]
"""
import os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

INTS = ["i64", "i32", "u8", "u32", "u64"]
RANGE = {"i64": (-2**63, 2**63-1), "i32": (-2**31, 2**31-1), "u8": (0, 255), "u32": (0, 2**32-1), "u64": (0, 2**64-1)}
TYPES = INTS + ["f64", "bool", "str", "[i64]", "[u8]", "[f64]", "[str]", "[[i64]]", "S", "[S]", "E", "[E]", "P", "[bool]", "Option<i64>", "Option<str>", "Box<str>", "Box<[i64]>", "[Box<str>]"]
MAPS = {"Map<str, i64>": ("str", "i64"), "Map<u8, [str]>": ("u8", "[str]"), "Map<i64, E>": ("i64", "E"), "Map<i32, Box<str>>": ("i32", "Box<str>")}
TYPES += list(MAPS) * 2
STRUCT = {"S": [("n", "i64"), ("s", "str"), ("v", "[i64]"), ("p", "P"), ("m", "Map<str, i64>")], "P": [("x", "i32"), ("y", "f64")], "W": [("e", "E"), ("k", "u8")], "Box<str>": [("a", "str"), ("c", "i32")], "Box<[i64]>": [("a", "[i64]"), ("c", "i32")]}
ENUM = {"E": [("Nil", []), ("Num", ["i64"]), ("Txt", ["str", "u8"]), ("Many", ["[E]"]), ("Pt", ["P", "[str]"]), ("Pair", ["E", "E"]), ("Via", ["W"]), ("Tab", ["Map<u8, [str]>"])], "Option<i64>": [("None", []), ("Some", ["i64"])], "Option<str>": [("None", []), ("Some", ["str"])]}
GENERIC = """struct Box<T> { a: T, c: i32 }
fn gid<T>(own x: T) -> T { return x }
fn gpick<T>(c: bool, a: T, b: T) -> T { if c { return clone(a) }
 return clone(b) }
fn gswap<T>(mut a: T, mut b: T) { let t = clone(a)
 a = clone(b)
 b = t }
fn gput<K, V>(own m: Map<K, V>, own k: K, own v: V) -> Map<K, V> { var r = m
 r[k] = v
 return r }
fn gbox<T>(own a: T) -> Box<T> { return Box { a: a, c: 3 } }"""
def copy(t): return t in INTS or t in ("f64", "bool", "P", "Option<i64>")

class G:
    def __init__(s, seed):
        s.r = random.Random(seed); s.n = 0; s.vars = []; s.fns = []; s.out = []; s.ind = 0; s.loop = 0; s.moved = set()
    def name(s, p="v"): s.n += 1; return f"{p}{s.n}"
    def emit(s, x): s.out.append("    " * s.ind + x)
    def lit(s, t):
        r = s.r
        if t in INTS:
            lo, hi = RANGE[t]
            c = r.random()
            if c < .75: v = r.randint(max(lo, -9), 9)
            elif c < .93: v = r.randint(max(lo, -1000), min(hi, 1000))
            else: v = r.choice([lo, hi, hi - 1, hi // 2])
            return f"{v}"
        if t == "f64": return r.choice(["0.0", "1.5", "-2.25", "3.0", "0.1", "1e10", "-7.75", "1e-7", "123456.789"])
        if t == "bool": return r.choice(["true", "false"])
        if t == "str": return '"' + "".join(r.choice(["a", "bc", " ", "한", "x9", "\\n", "{{"]) for _ in range(r.randint(0, 5))) + '"'
        return None
    def places(s, t, mut=False, whole=False):
        """Readable places of type t."""
        out = []
        for (n, vt, m) in s.vars:
            if (mut and not m) or n in s.moved: continue
            if vt == t: out.append(n)
            if whole: continue
            if vt in STRUCT:
                for f, ft in STRUCT[vt]:
                    if ft == t: out.append(f"{n}.{f}")
                    if ft == "P" and t in ("i32", "f64"): out.append(f"{n}.{f}." + ("x" if t == "i32" else "y"))
            if vt in MAPS and MAPS[vt][1] == t and s.r.random() < (.8 if mut else .15): out.append(("ky", n, vt))
            if vt.startswith("["):
                e = vt[1:-1]
                if e == t: out.append(("ix", n))
                if e in STRUCT:
                    for f, ft in STRUCT[e]:
                        if ft == t: out.append(("ix", n, "." + f))
        return out
    def index(s, n, d):
        r = s.r
        if r.random() < .03: return s.ex("i64", d - 1)
        return f"(abs({s.ex('i64', d-1)} % 1000) % max(len({n}), 1))" if r.random() < .8 else str(r.randint(0, 2))
    def show(s, p, d):
        if isinstance(p, str): return p
        if p[0] == "ky": return f"{p[1]}[{s.key(p[2], d)}]"
        return f"{p[1]}[{s.index(p[1], d)}]" + (p[2] if len(p) > 2 else "")
    def key(s, m, d):
        r = s.r; k = MAPS[m][0]
        if k == "str": return s.borrow("str", d) if r.random() < .3 else r.choice(['""', '"a"', '"bc"', '"한"', '"a long enough key to spill"'])
        return s.ex(k, d) if r.random() < .3 else f"({r.randint(0, 5)} as {k})"
    def borrow(s, t, d):
        ps = s.places(t)
        if ps and (d <= 0 or s.r.random() < .75): return s.show(s.r.choice(ps), d)
        return s.ex(t, d)
    def ex(s, t, d):
        """An owned value of type t."""
        r = s.r
        l = s.lit(t)
        if l is not None:
            if d <= 0:
                ps = [p for p in s.places(t) if isinstance(p, str)]
                if ps and copy(t) and r.random() < .7: return r.choice(ps)
                return f"({l} as {t})" if t in INTS and t != "i64" and r.random() < .5 else (l if t in ("i64","f64","bool","str") else f"({l} as {t})")
        ps = s.places(t)
        if ps and r.random() < .35:
            p = s.show(r.choice(ps), d)
            return p if copy(t) else f"clone({p})"
        fs = [f for f in s.fns if f[2] == t]
        if fs and d > 1 and r.random() < .15: return s.call(r.choice(fs), d)
        if d > 0 and r.random() < .08:
            if r.random() < .5: return f"gid({s.ex(t, d-1)})"
            return f"gpick({s.ex('bool', d-1)}, {s.borrow(t, d-1)}, {s.borrow(t, d-1)})"
        if r.random() < .12:
            for m in r.sample(list(MAPS), len(MAPS)):
                ps = [p for p in s.places(m) if isinstance(p, str)]
                if not ps: continue
                p = r.choice(ps)
                if t == "bool": return f"has({p}, {s.key(m, d-1)})"
                if t == "i64" and r.random() < .5: return f"len({p})"
                if t == MAPS[m][1]: return f"get_or({p}, {s.key(m, d-1)}, {s.ex(t, d-1)})"
                if t == f"[{MAPS[m][0]}]": return f"keys({p})"
                if t == f"[{MAPS[m][1]}]": return f"values({p})"
                if t == f"Option<{MAPS[m][1]}>": return f"get({p}, {s.key(m, d-1)})"
        if t in ("i64", "str") and r.random() < .1: return f"or({s.borrow(f'Option<{t}>', d-1)}, {s.ex(t, d-1)})"
        if t in MAPS:
            if d <= 0 or r.random() < .3: return f"mk_{ident(t)}()"
            return f"gput({s.ex(t, d-1)}, {s.ex(MAPS[t][0], d-1)}, {s.ex(MAPS[t][1], d-1)})"
        if t.startswith("Box<") and r.random() < .3 and d > 0: return f"gbox({s.ex(t[4:-1], d-1)})"
        if t in INTS:
            c = r.random()
            if c < .45: return f"({s.ex(t, d-1)} {r.choice(['+', '-', '*', '+', '-'])} {s.ex(t, d-1)})"
            if c < .55: return f"({s.ex(t, d-1)} {r.choice(['+%', '-%', '*%', '&', '|', '^'])} {s.ex(t, d-1)})"
            if c < .65: return f"({s.ex(t, d-1)} {r.choice(['/', '%'])} {r.choice([s.ex(t, d-1), '7', '3', '16'])})"
            if c < .7: return f"({s.ex(t, d-1)} {r.choice(['<<', '>>'])} {r.randint(0, 7)})"
            if c < .78 and t == "i64": return f"len({s.borrow(r.choice(['str', '[i64]', '[str]', '[E]', '[S]']), d-1)})"
            if c < .82 and t == "i64": return f"sum({s.borrow('[i64]', d-1)})"
            if c < .9: return f"{r.choice(['min', 'max'])}({s.ex(t, d-1)}, {s.ex(t, d-1)})"
            if c < .94: return f"({s.ex(r.choice(INTS + ['f64']), d-1)} as {t})"
            if c < .97: return f"abs({s.ex(t, d-1)})"
            return f"(~{s.ex(t, d-1)})"
        if t == "f64":
            c = r.random()
            if c < .6: return f"({s.ex(t, d-1)} {r.choice('+-*/')} {s.ex(t, d-1)})"
            if c < .7: return f"({s.ex(r.choice(INTS), d-1)} as f64)"
            if c < .8: return f"sum({s.borrow('[f64]', d-1)})"
            return f"{r.choice(['floor', 'ceil', 'abs', 'sqrt'])}({s.ex(t, d-1)})"
        if t == "bool":
            c = r.random()
            if c < .5:
                q = r.choice(INTS + ["f64"]); return f"({s.ex(q, d-1)} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {s.ex(q, d-1)})"
            if c < .7: return f"({s.borrow('str', d-1)} {r.choice(['<', '==', '!=', '>='])} {s.borrow('str', d-1)})"
            if c < .9: return f"({s.ex('bool', d-1)} {r.choice(['&&', '||'])} {s.ex('bool', d-1)})"
            return f"(!{s.ex('bool', d-1)})"
        if t == "str":
            c = r.random()
            if c < .4: return f"({s.borrow('str', d-1)} + {s.borrow('str', d-1)})"
            if c < .7: return f"str({s.ex(r.choice(INTS + ['f64', 'bool']), d-1)})"
            x = s.places("str")
            x = [p for p in x if isinstance(p, str)]
            if x: x = r.choice(x); return f"substr({x}, 0, len({x}) / 2)"
            return l
        if t in STRUCT:
            return f"{t.split('<')[0]} {{ " + ", ".join(f"{f}: {s.ex(ft, d-1)}" for f, ft in STRUCT[t]) + " }"
        if t in ENUM:
            v, ts = r.choice(ENUM[t]) if d > 0 else ENUM[t][r.randint(0, 1)]
            return f"{t.split('<')[0]}.{v}" + (f"({', '.join(s.ex(x, d-1) for x in ts)})" if ts else "")
        e = t[1:-1]
        k = r.randint(0, 4 if d > 0 else 1)
        if r.random() < .3: return f"[{s.ex(e, d-1)}; {r.randint(0, 5)}]" if d > -2 else f"mk_{ident(t)}()"
        if k == 0 or d < -2: return f"mk_{ident(t)}()"
        return "[" + ", ".join(s.ex(e, d-1) for _ in range(k)) + "]"
    def call(s, f, d):
        n, ps, rt = f
        a = []; used = set()
        for (m, t) in ps:
            if m == "mut":
                c = [p for p in s.places(t, True) if isinstance(p, str) and p.split(".")[0] not in used]
                if not c: return s.lit(rt) or f"mk_{ident(rt)}()" if rt else None
                p = s.r.choice(c); used.add(p.split(".")[0]); a.append("mut " + p)
            elif m == "own": a.append(s.ex(t, d - 1))
            else: a.append(s.borrow(t, d - 1))
        return f"{n}({', '.join(a)})"
    def print_of(s, d=1):
        r = s.r; t = r.choice(INTS + ["f64", "bool", "str"])
        e = s.borrow(t, d)
        if r.random() < .3 and '"' not in e and "{" not in e: s.emit(f'print("<{{{e}}}>")')
        else: s.emit(f"print({e}, len({s.borrow(r.choice(['[i64]', '[E]', '[str]', 'str']), 0)}))")
    def block(s, k, depth):
        s.ind += 1; sv = list(s.vars)
        for _ in range(k): s.mapstmt(depth) if s.r.random() < .15 else s.stmt(depth)
        s.vars = sv; s.ind -= 1
    def frozen(s, root):
        s.vars = [(n, t, m and n != root) for (n, t, m) in s.vars]
    def mapstmt(s, depth):
        r = s.r; m = r.choice(list(MAPS)); c = r.random(); d = r.randint(0, 2); kt, vt = MAPS[m]
        ps = [p for p in s.places(m, True) if isinstance(p, str)]
        if c < .25: n = s.name(); s.emit(f"var {n}: {m} = {s.ex(m, d)}"); s.vars.append((n, m, True)); return
        if c < .35:
            t = r.choice(TYPES); vs = [n for n, q, mu in s.vars if q == t and mu and n not in s.moved]
            if len(vs) > 1: a, b = r.sample(vs, 2); s.emit(f"gswap(mut {a}, mut {b})")
            return
        if not ps: return
        p = r.choice(ps); k = s.key(m, d)
        if c < .45: s.emit(f"{p}[{k}] = {s.ex(vt, d)}")
        elif c < .6: s.emit(f'print("rm", remove(mut {p}, {k}))')
        elif c < .63: s.emit(f"clear(mut {p})")
        elif c < .73 and vt == "i64": s.emit(f"add(mut {p}, {k}, {s.ex(vt, d)})")
        elif c < .8 and kt != "str": s.emit(f"for q in 0..{r.choice([3, 9, 40])} {{ {p}[(q * {r.choice([1, 3, 6])}) as {kt}] = {s.ex(vt, 0)} }}")
        elif c < .85 and kt != "str": s.emit(f"for q in 0..{r.choice([3, 9, 40])} {{ let {s.name()} = remove(mut {p}, (q * 2) as {kt}) }}")
        elif c < .92 and "." not in p: s.emit(f"if has({p}, {k}) {{ print(1) }}")
        elif depth > 0 and s.loop < 2:
            a, b = s.name("x"), s.name("x"); sv = list(s.vars)
            s.emit(f"for {a}, {b} in {p} {{"); s.frozen(p.split(".")[0]); s.vars += [(a, kt, False), (b, vt, False)]; s.loop += 1
            s.block(r.randint(1, 3), depth - 1); s.loop -= 1; s.vars = sv; s.emit("}")
    def stmt(s, depth):
        r = s.r; c = r.random(); d = r.randint(0, 3)
        if c < .3 or not s.vars:
            t = r.choice(TYPES); n = s.name(); m = r.random() < .7
            e = s.ex(t, d)
            s.emit(f"{'var' if m else 'let'} {n}: {t} = {e}"); s.vars.append((n, t, m))
        elif c < .45:
            t = r.choice(TYPES); ps = s.places(t, True)
            if not ps: return
            s.emit(f"{s.show(r.choice(ps), 1)} = {s.ex(t, d)}")
        elif c < .52:
            t = r.choice(INTS + ["f64", "str"]); ps = s.places(t, True)
            if not ps: return
            s.emit(f"{s.show(r.choice(ps), 1)} {'+=' if t == 'str' else r.choice(['+=', '-=', '*='])} {s.ex(t, d)}")
        elif c < .62:
            t = r.choice([t for t in TYPES if t[0] == "["]); ps = s.places(t, True)
            if not ps or s.loop > 1: return
            p = s.show(r.choice(ps), 0); q = r.random()
            if q < .6: s.emit(f"push(mut {p}, {s.ex(t[1:-1], d)})")
            elif "[" in p: return
            elif q < .75: s.emit(f"if len({p}) > 0 {{ let {s.name()} = pop(mut {p}) }}")
            elif q < .85: s.emit(f"if len({p}) > 1 {{ swap(mut {p}, 0, len({p}) - 1) }}")
            elif q < .93: s.emit(f"truncate(mut {p}, {r.randint(0, 4)})")
            else: s.emit(f"clear(mut {p})")
        elif c < .7 and depth > 0:
            s.emit(f"if {s.ex('bool', d)} {{"); s.block(r.randint(1, 3), depth - 1)
            if r.random() < .5: s.emit("} else {"); s.block(r.randint(1, 3), depth - 1)
            s.emit("}")
        elif c < .77 and depth > 0 and s.loop < 2:
            n = s.name("i"); sv = list(s.vars)
            s.emit(f"for {n} in {r.randint(-2, 1)}..{r.randint(0, 9)} {{"); s.vars.append((n, "i64", False)); s.loop += 1
            s.block(r.randint(1, 3), depth - 1)
            if r.random() < .3: s.ind += 1; s.emit(f"if {s.ex('bool', 1)} {{ {r.choice(['break', 'continue'])} }}"); s.ind -= 1
            s.loop -= 1; s.vars = sv; s.emit("}")
        elif c < .83 and depth > 0 and s.loop < 2:
            t = r.choice([t for t in TYPES if t[0] == "["]); ps = [p for p in s.places(t) if isinstance(p, str)]
            if not ps: return
            p = r.choice(ps); n = s.name("x"); sv = list(s.vars)
            s.emit(f"for {n} in {p} {{"); s.frozen(p.split(".")[0]); s.vars.append((n, t[1:-1], False)); s.loop += 1
            s.block(r.randint(1, 3), depth - 1); s.loop -= 1; s.vars = sv; s.emit("}")
        elif c < .89 and depth > 0:
            ps = s.places("E")
            if not ps: return
            q = r.choice(ps); p = s.show(q, 0); root = p.split("[")[0].split(".")[0]; sv = list(s.vars)
            s.emit(f"match {p} {{"); s.ind += 1; s.frozen(root); sv2 = list(s.vars)
            for v, ts in ENUM["E"]:
                bs = [s.name("b") for _ in ts]; s.emit(v + (f"({', '.join(bs)})" if bs else "") + " => {")
                s.vars = sv2 + [(b, t, False) for b, t in zip(bs, ts)]; s.block(r.randint(0, 2), depth - 1); s.emit("}")
            s.ind -= 1; s.vars = sv; s.emit("}")
        elif c < .93:
            # Move a whole variable, then stop using it.
            cand = [(n, t) for (n, t, m) in s.vars if n[0] == "v" and not copy(t) and n not in s.moved]
            if not cand or s.loop: return
            n, t = r.choice(cand)
            if (n, t, True) not in s.vars and (n, t, False) in s.vars and s.isfrozen(n): return
            k = s.name(); s.emit(f"var {k} = {n}"); s.moved.add(n); s.vars = [v for v in s.vars if v[0] != n] + [(k, t, True)]
        elif c < .96 and s.fns:
            f = r.choice(s.fns); e = s.call(f, 2)
            if e and "(" in e and e.startswith(f[0]): s.emit(e if f[2] is None else f"let {s.name('u')} = {e}")
        else: s.print_of()
    def isfrozen(s, n): return True
    def dump(s, n, t, d=0):
        """Print everything reachable."""
        if t in INTS + ["f64", "bool", "str"]: s.emit(f'print("{n}=", {n})' if "[" not in n else f"print({n})")
        elif t in STRUCT:
            for f, ft in STRUCT[t]: s.dump(f"{n}.{f}", ft, d)
        else: s.emit(f"dump_{ident(t)}({n})")
    def program(s):
        s.out += GENERIC.split("\n")
        for k, f in STRUCT.items():
            if "<" in k: continue
            s.emit(f"struct {k} {{ " + ", ".join(f"{a}: {b}" for a, b in f) + " }")
        for k, v in ENUM.items():
            if "<" in k: continue
            s.emit(f"enum {k} {{ " + ", ".join(a + (f"({', '.join(ts)})" if ts else "") for a, ts in v) + " }")
        for t in TYPES:
            if t[0] == "[":
                s.emit(f"fn mk_{ident(t)}() -> {t} {{ return [] }}")
                s.emit(f"fn dump_{ident(t)}(a: {t}) {{"); s.ind += 1; s.emit('print("len", len(a))'); s.emit("for x in a {"); s.ind += 1; s.dump("x", t[1:-1]); s.ind -= 1; s.emit("}"); s.ind -= 1; s.emit("}")
        for m, (kt, vt) in MAPS.items():
            s.emit(f"fn mk_{ident(m)}() -> {m} {{ return map() }}")
            s.emit(f"fn dump_{ident(m)}(a: {m}) {{"); s.ind += 1; s.emit('print("map", len(a))'); s.emit("for k, v in a {"); s.ind += 1
            s.dump("k", kt); s.dump("v", vt); s.ind -= 1; s.emit("}"); s.ind -= 1; s.emit("}")
        for en in ENUM:
            s.emit(f"fn dump_{ident(en)}(e: {en}) {{"); s.ind += 1; s.emit("match e {")
            for v, ts in ENUM[en]:
                bs = [f"q{i}" for i in range(len(ts))]; s.emit(v + (f"({', '.join(bs)})" if bs else "") + f' => {{ print("{v}")'); s.ind += 1
                for b, t in zip(bs, ts): s.dump(b, t)
                s.ind -= 1; s.emit("}")
            s.emit("}"); s.ind -= 1; s.emit("}")
        for _ in range(s.r.randint(1, 4)):
            n = s.name("f"); ps = [(s.r.choice(["", "mut", "own"]), s.r.choice(TYPES)) for _ in range(s.r.randint(0, 4))]; rt = s.r.choice(TYPES + [None, None])
            names = [s.name("v" if m == "own" else "p") for m, _ in ps]
            s.emit(f"fn {n}(" + ", ".join(f"{m} {a}: {t}".strip() for a, (m, t) in zip(names, ps)) + ")" + (f" -> {rt}" if rt else "") + " {")
            s.vars = [(a, t, m == "mut") for a, (m, t) in zip(names, ps)]
            s.block2(s.r.randint(1, 5), rt); s.emit("}"); s.vars = []
            s.fns.append((n, ps, rt))
        ks = [s.kernel() for _ in range(s.r.randint(1, 3) if s.r.random() < .15 else 0)]
        s.emit("fn main() {"); s.ind = 1
        for k in ks: s.use_kernel(k)
        for _ in range(s.r.randint(4, 16)): s.mapstmt(2) if s.r.random() < .25 else s.stmt(2)
        for n, t, _ in s.vars:
            if n not in s.moved: s.dump(n, t)
        s.ind = 0; s.emit("}")
        return "\n".join(s.out) + "\n"
    def kernel(s):
        """A function full of simple indexed loops, for the loop optimizer."""
        r = s.r; n = s.name("k"); T = r.choice(["i64", "i32", "u8", "u32", "f64", "u64"]); c = [0]
        def ix(vs, d=2):
            q = r.random()
            if d == 0 or q < .5: return r.choice(vs + vs + ["w", str(r.randint(0, 2))])
            return f"({ix(vs, d-1)} {r.choice('++++++--*')} {ix(vs, d-1)})"
        def at(vs): return r.choice([f"a[{ix(vs)}]", f"b[{ix(vs)}]", f"g[{ix(vs, 1)}][{ix(vs, 1)}]", f"a[{vs[-1]}]", f"b[{vs[-1]}]"])
        def val(vs, d=2):
            q = r.random()
            if d == 0 or q < .4: return at(vs) if r.random() < .8 else s.lit(T) if T == "f64" else str(r.randint(1, 5))
            if q < .5 and T == "i64": return r.choice(vs)
            if q < .6: return f"{r.choice(['min', 'max'])}({val(vs, d-1)}, {val(vs, d-1)})"
            return f"({val(vs, d-1)} {r.choice(['+', '-', '*', '+', '/ 3 +' if T != 'f64' else '/'])} {val(vs, d-1)})"
        s.emit(f"fn {n}(mut a: [{T}], b: [{T}], mut g: [[{T}]], w: i64, lo: i64, hi: i64) -> i64 {{"); s.ind += 1
        s.emit("var t = 0"); s.emit("var cnt = 0")
        for _ in range(r.randint(1, 3)):
            vs = []; two = r.random() < .4
            if two: s.emit("for y in 0..3 {"); vs.append("y"); s.ind += 1
            s.emit(f"for x in {r.choice(['lo', '0', 'lo + 1', '1'])}..{r.choice(['hi', 'hi', 'hi', 'hi - 1', 'len(a)', 'len(a) - w'])} {{"); vs.append("x"); s.ind += 1
            if r.random() < .5: s.emit(f"let q = {ix(vs)}"); vs.append("q")
            for _ in range(r.randint(1, 3)):
                z = r.random(); d = r.choice([f"a[{vs[-1]}]", at(vs).replace("b[", "a[")])
                if z < .5: s.emit(f"{d} = {val(vs)}")
                elif z < .65: s.emit(f"{d} {r.choice(['+=', '-=', '*='])} {val(vs, 1)}")
                elif z < .75: s.emit(f"if {val(vs, 1)} < {val(vs, 1)} {{ cnt += {r.randint(1, 3)} }} else {{ {d} = {val(vs, 1)} }}")
                elif z < .85: s.emit(f"t += {r.choice(vs)} * {r.randint(1, 9)}")
                elif z < .92 and T not in ("f64", "i64", "u64"): s.emit(f"cnt += ({at(vs)} as i64)")
                else: s.emit(f"let z{s.n} = {val(vs, 1)}"); s.emit(f"{d} = z{s.n}"); s.n += 1
            s.ind -= 1; s.emit("}")
            if two: s.ind -= 1; s.emit("}")
        s.emit("return t + cnt"); s.ind -= 1; s.emit("}")
        return n, T
    def use_kernel(s, k):
        n, T = k; r = s.r; m = r.choice([1, 5, 9, 20, 40]); big = r.random() < .15; a, b, g = s.name("ka"), s.name("kb"), s.name("kg")
        cast = "" if T == "i64" else f" as {T}"; mul = "" if T == "u8" else (" * 1000003" if big else "")
        s.emit(f"var {a}: [{T}] = []"); s.emit(f"var {b}: [{T}] = []")
        s.emit(f"for i in 0..{m + r.choice([0, 3, 12, 60])} {{ push(mut {a}, (i * 7 % 50{mul}){cast})"); s.emit(f"push(mut {b}, (i * 5 % 31{mul}){cast}) }}")
        s.emit(f"var {g} = [clone({a}); {r.randint(4, 40)}]")
        s.emit(f"print({n}(mut {a}, {b}, mut {g}, {r.randint(0, 2)}, {r.choice([0, 0, 1, 2, 2, 3, -1])}, {r.choice([m, m, m, m - 1, m + 1, 0])}))")
        s.emit(f"for x in {a} {{ write(x, \" \") }}"); s.emit(f"for y in {g} {{ for x in y {{ write(x, \",\") }} }}"); s.emit("print()")
    def kernels(s):
        k = s.kernel(); s.emit("fn main() {"); s.ind = 1; s.use_kernel(k); s.ind = 0; s.emit("}")
        return "\n".join(s.out) + "\n"
    def block2(s, k, rt):
        s.ind += 1
        for _ in range(k): s.stmt(2)
        if rt: s.emit(f"return {s.ex(rt, 2)}")
        s.ind -= 1

def ident(t): return re.sub(r"[], >]", "", t.replace("[", "A").replace("<", "_"))

KERNELS = "--kernels" in sys.argv
def one(jubo, seed, asan, d):
    src = G(seed).kernels() if KERNELS else G(seed).program(); f = f"{d}/p{seed}.jubo"; open(f, "w").write(src)
    c = subprocess.run([jubo, "check", f], capture_output=True)
    if c.returncode: return "reject", c.stderr.decode()
    i = subprocess.run([jubo, "interp", f], capture_output=True, timeout=60)
    env = dict(os.environ, **({"JUBO_ASAN": "1"} if asan else {}))
    lv = random.Random(seed).choice(["-O0", "-O1", "-O2", "-O3"]) if not asan else "-O1"
    b = subprocess.run([jubo, "build", f, "-o", f"{d}/p{seed}", lv], capture_output=True, env=env)
    if b.returncode: return "BUILD", b.stderr.decode()[:2000]
    n = subprocess.run([f"{d}/p{seed}"], capture_output=True, timeout=60, env=dict(os.environ, ASAN_OPTIONS="detect_leaks=1:use_sigaltstack=0"))
    os.remove(f"{d}/p{seed}")
    # Overflow in a vectorized loop names a line of the loop, maybe not the first to overflow.
    e = [re.sub("(넘침) .*", r"\1", x.stderr.decode(errors="replace")) for x in (i, n)]
    if (i.returncode, i.stdout, e[0]) != (n.returncode, n.stdout, e[1]):
        return "DIFF", f"{lv} interp {i.returncode} {i.stderr[-300:].decode(errors='replace')}\nnative {n.returncode} {n.stderr[:1500].decode(errors='replace')}"
    os.remove(f); return "trap" if i.returncode else "ok", ""

if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if x[0] != "-"]; asan = "--asan" in sys.argv
    n = int(a[1]); s0 = int(a[2]) if len(a) > 2 else 0
    d = tempfile.mkdtemp(prefix="jubofuzz"); tally = {}; shown = 0; why = {}
    with ThreadPoolExecutor(os.cpu_count()) as ex:
        for seed, (k, m) in zip(range(s0, s0 + n), ex.map(lambda x: one(a[0], x, asan, d), range(s0, s0 + n))):
            tally[k] = tally.get(k, 0) + 1
            if k == "reject": w = m.split("\n")[0]; why[w] = why.get(w, 0) + 1
            if k in ("DIFF", "BUILD") and shown < 5: shown += 1; print(k, f"{d}/p{seed}.jubo", m, flush=True)
    print(tally)
    if "-v" in sys.argv: print(sorted(why.items(), key=lambda x: -x[1])[:12])
    sys.exit(1 if tally.get("DIFF") or tally.get("BUILD") else 0)
