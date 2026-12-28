#!/usr/bin/env python3
"""Interleaved timing: run.py DIR ROUNDS [names]. Reports the best and the median of each."""
import subprocess, sys, time, os, glob, statistics as st
d, r = sys.argv[1], int(sys.argv[2])
names = sys.argv[3:] or sorted({os.path.basename(x)[:-2] for x in glob.glob(d + "/*.j")})
print(f"{'':10}{'Jubo':>16}{'Rust':>16}{'Blood':>16}   Blood/Jubo")
for n in names:
    t = {k: [] for k in "jrb"}; out = {}
    for i in range(r):
        for k in ("jrb" if i % 2 == 0 else "brj"):
            p = f"{d}/{n}.{k}"
            if not os.path.exists(p): continue
            s = time.perf_counter(); o = subprocess.run([p], capture_output=True).stdout; t[k].append(time.perf_counter() - s); out[k] = o
    cell = lambda k: f"{min(t[k]):7.3f} ({st.median(t[k]):6.3f})" if t[k] else "-"
    if n in ("words", "mapint"): out = {k: v.split()[:2] and b" ".join(v.split()[:2]) for k, v in out.items()}  # Rust maps have no order
    ok = "" if len(set(out.values())) == 1 else "  OUTPUT DIFFERS " + str(out)
    print(f"{n:10}{cell('j')} {cell('r')} {cell('b')}   {st.median(t['b'])/st.median(t['j']) if t['b'] else 0:5.2f}{ok}", flush=True)
