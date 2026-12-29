#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d "$PWD/check.XXXXXX")
trap 'rm -rf "$d"' EXIT
cp src/*.lean "$d"
cd "$d"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
ulimit -s 65536
lean --version
for name in Ports16 Exhaust16 Routes16; do
  lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" | tee "$name.log"
  if grep -Eq 'sorryAx|ofReduceBool' "$name.log"; then exit 2; fi
  leanchecker --verbose "$name" >replay 2>&1
  cat replay
  test "$(cat replay)" = "replaying $name"
done
