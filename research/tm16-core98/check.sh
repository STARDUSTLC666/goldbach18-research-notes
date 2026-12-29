#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
d=$(mktemp -d "$root/.build.XXXXXXXX")
trap 'rm -rf "$d"' EXIT
cp src/*.lean "$d"/
cd "$d"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
ulimit -s 65536
lean --version
for name in TmGoldbach17BlankSearch CoreSize16 CoreTrap16 Pivot16 ReturnGraph16 PivotPath16 SharpGraph16 Drift16; do
 echo "checking $name"
 lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" >"$name.log" || { head -80 "$name.log";exit 1; }
 cat "$name.log"
 if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log";then exit 2;fi
 leanchecker --verbose "$name" > "$name.replay" 2>&1 || { cat "$name.replay";exit 3; }
 test "$(cat "$name.replay")" = "replaying $name"
 cat "$name.replay"
done
echo "kernel replay complete"
