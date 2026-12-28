#!/usr/bin/env python3
"""Run every example in the guide. usage: docs.py JUBO [--write] [FILE...]

A ```jubo block is saved under the name in its first line (// 파일: 이름, or // file: name). A ```text block that
starts with "> " is a command and exactly what it prints. --write fills in the output.
"""
import os, re, subprocess, sys, tempfile
a = [x for x in sys.argv[1:] if x != "--write"]; write = "--write" in sys.argv
J = os.path.abspath(a[0]); files = a[1:] or ["docs/사용법.md", "README.en.md"]; bad = ran = 0
for f in files:
    d = tempfile.mkdtemp(); src = open(f, encoding="utf-8").read()
    def block(m):
        global bad, ran
        lang, body = m[1], m[2]
        if lang == "jubo":
            n = re.match(r"// (?:파일|file): (\S+)\n", body)
            if not n: print("이름 없는 예제:", body[:60]); bad += 1; return m[0]
            p = os.path.join(d, n[1]); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w", encoding="utf-8").write(body)
        elif lang == "text" and body.startswith("> "):
            cmd = body.split("\n")[0][2:]; ran += 1
            env = dict(os.environ, JUBO_THREADS="4")
            r = subprocess.run(re.sub(r"\bjubo (?=run|check|test|interp|build)", J + " ", cmd), shell=True, cwd=d, capture_output=True, env=env, timeout=60)
            out = r.stdout.decode() + r.stderr.decode()
            new = "> " + cmd + "\n" + out.rstrip("\n") + "\n"
            if write: return f"```text\n{new}```"
            if new != body: bad += 1; print(f"다름 ({f}): {cmd}\n--- 문서\n{body}--- 실제\n{new}")
        return m[0]
    out = re.sub(r"```(\w+)\n(.*?)```", block, src, flags=re.S)
    if write: open(f, "w", encoding="utf-8").write(out)
print(f"설명서 명령 {ran}개, 다름 {bad}개"); sys.exit(bad > 0)
