#!/usr/bin/env bash
# Run in a Lean 4.36.0 environment with absolute Mathlib LEAN_PATH entries.
set -euo pipefail
ulimit -s 65536
cd "$(dirname "$0")"
root="$PWD"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
cp src/*.lean "$build"/
cd "$build"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean --version
while read -r name; do
  echo "checking $name"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    "$name.lean" -o "$name.olean" 2>&1 | tee "$name.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log"; then
    echo "Unexpected axiom in $name" >&2
    exit 1
  fi
done < "$root/boot-order.txt"
while read -r name; do
  leanchecker --verbose "$name" 2>&1 | tee "$name.replay"
  test "$(cat "$name.replay")" = "replaying $name"
done < "$root/boot-order.txt"
echo "kernel replay complete"
