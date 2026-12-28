#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
cd "$(dirname "$0")"
root=$PWD
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp src/*.lean "$build/"
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
lean --version
while read -r name;do
  echo "checking $name"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$name.lean" -o "$name.olean" > "$name.log" 2>&1 || { cat "$name.log";exit 1; }
  cat "$name.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log";then exit 1;fi
  leanchecker --verbose "$name" >"$name.replay" 2>&1 || { cat "$name.replay";exit 1; }
  test "$(cat "$name.replay")" = "replaying $name"
  cat "$name.replay"
done < "$root/order.txt"
echo "kernel replay complete"
