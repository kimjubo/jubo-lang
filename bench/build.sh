#!/bin/sh
# usage: bench/build.sh OUTDIR   (jubo, rustc, blood on PATH)
cd "$(dirname "$0")" || exit 1; O=$1; mkdir -p "$O"
for f in jubo/*.jubo; do n=$(basename "$f" .jubo)
  jubo build "$f" -o "$O/$n.j"
  rustc -C opt-level=3 -C target-cpu=native -C overflow-checks=yes "rust/$n.rs" -o "$O/$n.r"
  (cd "blood/$n" && BLOOD_CPU=native blood build --opt 3 -o "$O/$n.b")
done
