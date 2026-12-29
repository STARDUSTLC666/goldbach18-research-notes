#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
base=$root/../tm16-local99
d=$(mktemp -d "$root/.build.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
cp "$base"/src/*.lean "$d"/
cd "$d"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
ulimit -s 131072
while read -r name;do
  echo "checking base $name"
  lean -s 131072 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" >"$name.log" || { cat "$name.log";exit 1; }
  if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log"; then exit 2; fi
  leanchecker --verbose "$name" >"$name.replay" 2>&1 || { cat "$name.replay";exit 3; }
  test "$(cat "$name.replay")" = "replaying $name"
  cat "$name.replay"
done < "$base/order.txt"
bash "$root/replay.sh"
