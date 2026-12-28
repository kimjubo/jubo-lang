#!/usr/bin/env python3
"""Map against Python's dict: same random operations, same answers. usage: mapmodel.py JUBO [ROUNDS]"""
import random, subprocess, sys, tempfile
J = sys.argv[1]; d = tempfile.mkdtemp(); bad = 0
def model(ops, kt):
    # Jubo keeps insertion order; removing moves the last entry into the gap.
    ks, m, out = [], {}, []
    for o, k, v in ops:
        k = f"k{k}" if kt == "str" else k
        if o == 0:
            if k not in m: ks.append(k)
            m[k] = v
        elif o == 1:
            if k in m:
                del m[k]; i = ks.index(k); ks[i] = ks[-1]; ks.pop(); out.append("true")
            else: out.append("false")
        elif o == 2: out.append(str(m.get(k, -1)))
        elif o == 3:
            if k not in m: ks.append(k)
            m[k] = m.get(k, 0) + v
        elif o == 4: ks, m = [], {}
    return out + [str(len(ks))] + [f"{k} {m[k]}" for k in ks]
for seed in range(int(sys.argv[2]) if len(sys.argv) > 2 else 24):
    r = random.Random(seed); kt = ["i64", "str", "u8", "i32", "u64"][seed % 5]
    n = r.choice([50, 2000, 6000]); span = 256 if kt == "u8" else r.choice([20, 300, 3000])
    w = r.choice([[5, 3, 2, 2], [2, 5, 1, 1], [8, 1, 1, 1]])
    # Keys apart by large powers of two would pile up under a weak hash.
    step = 1 if kt == "u8" else r.choice([1, 1 << 12, 7]) if kt == "i32" else r.choice([1, 1 << 40, 1 << 20, 7])
    ops = [(4, 0, 0) if r.random() < .0005 else (r.choices(range(4), w)[0], r.randrange(span) * step, r.randrange(1000)) for _ in range(n)]
    f = f"{d}/m{seed}.jubo"; key = '"k" + str(k)' if kt == "str" else f"k as {kt}" if kt != "i64" else "k + 0"
    open(f, "w").write("fn main() {\n var m: Map<%s, i64> = map()\n let o = [%s]\n let ks = [%s]\n let vs = [%s]\n for j in 0..len(o) {\n  let k = ks[j]\n  let q = %s\n  let v = vs[j]\n"
        "  if o[j] == 0 { m[q] = v }\n  if o[j] == 1 { print(remove(mut m, q)) }\n  if o[j] == 2 { print(get_or(m, q, -1)) }\n  if o[j] == 3 { add(mut m, q, v) }\n  if o[j] == 4 { clear(mut m) }\n }\n"
        " print(len(m))\n for k, v in m { print(k, v)\n  assert(m[k] == v, \"다름\") }\n}\n" % (kt, *(", ".join(str(x[i]) for x in ops) for i in range(3)), key))
    want = model(ops, kt)
    for how in ("run", "interp"):
        p = subprocess.run([J, how, f], capture_output=True, text=True)
        if p.returncode or p.stdout.split("\n")[:-1] != want: bad += 1; print("다름", how, f, p.stderr[:200])
print("맵 대조:", "모두 같음" if not bad else f"{bad}개 다름"); sys.exit(bad > 0)
