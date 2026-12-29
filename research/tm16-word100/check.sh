#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
base="$root/../tm16-local99"
dir=$(mktemp -d "$root/.build.XXXXXXXX")
trap 'rm -rf "$dir"' EXIT
cp "$base"/src/*.lean "$root"/src/*.lean "$dir"/
cd "$dir"
python3 -B "$root/gen.py" "$base/src"
cmp ParityRows.lean "$root/src/ParityRows.lean"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
ulimit -s 131072
lean --version
for order in "$base/order.txt" "$root/order.txt"; do
  while read -r name; do
    echo "checking $name"
    lean -s 131072 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" >"$name.log" || { cat "$name.log";exit 1; }
    cat "$name.log"
    if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log"; then exit 2; fi
    leanchecker --verbose "$name" >"$name.replay" 2>&1 || { cat "$name.replay";exit 3; }
    test "$(cat "$name.replay")" = "replaying $name"
    cat "$name.replay"
  done < "$order"
done
echo 'kernel replay complete'
