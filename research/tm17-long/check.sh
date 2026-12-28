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

if [[ ${JOBS:-1} = 3 ]]; then
  check_module Tape68
  series SplitBase SplitView SplitTrial SplitJoin LongBase LongFront LongMoves \
    LongTape LongBarrier LongBlocks LongTail LongMetric LongPath & mach=$!
  series Row17 Driver17 Bound17 Target17 Defs Sound PrimeLists & defs=$!
  wait "$defs"
  series BitRange{0..8} & low=$!
  series BitRange{9..17} & high=$!
  wait "$mach"
  series LongClause LongRows & rows=$!
  wait "$low"
  wait "$high"
  series LongWatch LongGuard LongGuardMoves LongGuardTail LongNever LongNext LastTwo17 & guards=$!
  check_module LongBits
  wait "$rows"
  check_module LongRefuted
  check_module LongCutoff
  wait "$guards"
  check_module LongInputs
  series FamilyCore FamilyTrace FamilyPlan
  series Family0 Family2 Family4 & even=$!
  series Family1 Family3 Family5 & odd=$!
  wait "$even"
  wait "$odd"
  series FamilyMap FamilyIndex
else
  while read -r name;do check_module "$name";done < "$root/order.txt"
fi
while read -r name;do
  cat "$name.log"
  test "$(cat "$name.replay")" = "replaying $name"
  cat "$name.replay"
done < "$root/order.txt"
echo "kernel replay complete"
