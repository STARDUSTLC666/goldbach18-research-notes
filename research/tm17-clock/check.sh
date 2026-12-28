#!/usr/bin/env bash
# Run from an environment with absolute Lean / Mathlib library paths.
set -euo pipefail
ulimit -s 65536
cd "$(dirname "$0")"
root=$PWD
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
# Use the three sibling directories in the repository or in the ZIP.
for name in $(cat order.txt); do
  if [ -f "src/$name.lean" ];then srcdir=src
  elif [ "$name" = Start17 ];then srcdir=../tm17-dual/src
  elif [ -f "../tm17-fold/src/$name.lean" ];then srcdir=../tm17-fold/src
  else srcdir=../tm17-recover/src;fi
  cp "$srcdir/$name.lean" "$build/"
done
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

check_module Upstream & upstream=$!
series Defs Sound SmallPrimes & bits=$!
check_module Tape68
series SplitBase SplitView SplitTrial SplitJoin RecoverCore RecoverMove RecoverExit RecoverFront RecoverRange RecoverStop WheelBase WheelEnd WheelEven WheelGroup WheelThree WheelL & progress=$!
series Row17 Driver17 Bound17 Target17 Start17
wait "$upstream"
check_module Fold17
series FoldRows FoldCells FoldCycle FoldResult FoldClock & rows=$!
series FoldData Recording LearnRules LearnProof
wait "$rows"
wait "$bits"
wait "$progress"
series Rigid17 FoldInterval Stride17 FourStarts Ray75 Thirty WheelGrow WheelStarts WheelCount WheelResult
while read -r name;do
  cat "$name.log"
  test "$(cat "$name.replay")" = "replaying $name"
  cat "$name.replay"
done < "$root/order.txt"
echo "kernel replay complete"
