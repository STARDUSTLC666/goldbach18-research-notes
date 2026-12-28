#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mode=${1:-help}

case "$mode" in
  lean)
    cd lean
    "${LEAN:-lean}" -j1 -o "$work/LastTwo17.olean" LastTwo17.lean > "$work/lean.txt"
    diff -u expected.txt "$work/lean.txt"
    cat "$work/lean.txt"
    exit 0 ;;
  replay|full) ;;
  *) printf 'Usage: bash verify.sh lean|replay|full\n' >&2; exit 2 ;;
esac

cd finite
compile() {
    "${CXX:-g++}" -std=c++17 -O3 -Wall -Wextra "$1.cc" -o "$work/$1"
}
rows=expected/neighborSix.log
if [[ "$mode" == full ]]; then
    compile NeighborSix
    "$work/NeighborSix" > "$work/neighborSix.log" 2> "$work/neighborSix.stat"
    diff -u expected/neighborSix.stat "$work/neighborSix.stat"
    diff -u expected/neighborSix.log "$work/neighborSix.log"
    rows="$work/neighborSix.log"
    cat "$work/neighborSix.stat"
fi
python3 -B Long17.py > "$work/long17.log"
diff -u expected/long17.log "$work/long17.log"
python3 -B CheckSix.py "$rows" > "$work/checkSix.log"
diff -u expected/checkSix.log "$work/checkSix.log"
cat "$work/checkSix.log"
python3 -B OrbitSix.py > "$work/orbitSix.log"
diff -u expected/orbitSix.log "$work/orbitSix.log"
cat "$work/orbitSix.log"
compile OrbitUnion
"$work/OrbitUnion" 6 > "$work/orbitUnion6.log"
diff -u expected/orbitUnion6.log "$work/orbitUnion6.log"
tail -1 "$work/orbitUnion6.log"
echo "verified $mode"
