#!/bin/sh
# usage: tests/run.sh [JUBO]
cd "$(dirname "$0")/.." || exit 1
J=${1:-target/release/jubo}; bad=0; T=$(mktemp -d)
for f in tests/reject/*.jubo tests/multi/reach_*.jubo tests/multi/bad_*.jubo; do "$J" check "$f" >/dev/null 2>&1 && { echo "통과하면 안 됨: $f"; bad=1; }; done
for f in tests/trap/*.jubo tests/multi/trap_*.jubo tests/pass/*.jubo examples/*.jubo examples/*/main.jubo; do
    "$J" run "$f" >"$T/n" 2>&1; a=$?; "$J" interp "$f" >"$T/i" 2>&1; b=$?
    case $f in */trap/*|*/trap_*) [ $a = 101 ] || { echo "멈춰야 함: $f"; bad=1; } ;; *) [ $a = 0 ] || { echo "실패: $f"; bad=1; } ;; esac
    [ $a = $b ] || { echo "종료 코드 다름: $f"; bad=1; }
    # 스택 넘침은 줄 번호가 없다.
    case $f in */deep.jubo) ;; *) cmp -s "$T/n" "$T/i" || { echo "출력 다름: $f"; bad=1; } ;; esac
done
rm -r "$T"
[ $bad = 0 ] && echo "모두 통과"
exit $bad
