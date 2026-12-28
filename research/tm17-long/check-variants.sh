#!/usr/bin/env bash
# Run from an environment with absolute Lean / Mathlib library paths.
set -euo pipefail
ulimit -s 65536
cd "$(dirname "$0")"
root=$PWD
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp src/*.lean "$build"/
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
lean --version

check_module() {
  local name=$1
  echo "checking $name"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
       "$name.lean" -o "$name.olean" >"$name.log" 2>&1 || { head -60 "$name.log"; return 1; }
  if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log"; then
    echo "Unexpected axiom in $name" >&2
    return 1
  fi
  leanchecker --verbose "$name" >"$name.replay" 2>&1 || { cat "$name.replay"; return 1; }
  test "$(cat "$name.replay")" = "replaying $name"
}
series() {
  local name
  for name in "$@"; do check_module "$name"; done
}

series Tape68 SplitBase SplitView SplitTrial SplitJoin LongBase LongFront LongMoves LongTape GapBase GapEntry GapDown GapReset GapSkip GapOrbit GapLive Sparse SparseShift SparseTrap
while read -r name;do
  cat "$name.log"
  test "$(cat "$name.replay")" = "replaying $name"
  cat "$name.replay"
done < "$root/variant-order.txt"
echo "kernel replay complete"
