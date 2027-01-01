#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
d=$(mktemp -d "$root/.build.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
cp ../tm16-quickstream102/src/*.lean "$d"/
cp src/*.lean "$d"/
cd "$d"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
ulimit -s 131072
lean --version
while read -r name;do
 echo "checking $name"
 lean -s 131072 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" >"$name.log" || { head -50 "$name.log";exit 1; }
 cat "$name.log"
 if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log";then exit 2;fi
 leanchecker --verbose "$name" >"$name.replay" 2>&1 || { cat "$name.replay";exit 3; }
 test "$(cat "$name.replay")" = "replaying $name"
 cat "$name.replay"
done < <(cat "$root/../tm16-quickstream102/order.txt" "$root/order.txt")
echo "kernel replay complete"
