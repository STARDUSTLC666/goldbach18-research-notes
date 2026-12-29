#!/usr/bin/env bash
# Run from a fresh Lean build directory containing the compiled R99 base.
set -eu
root=$(cd "$(dirname "$0")" && pwd)
cp "$root"/src/*.lean .
python3 -B "$root"/generate.py
cmp Path84.lean "$root"/src/Path84.lean
cmp Lower84.lean "$root"/src/Lower84.lean
echo 'Both generated sources match.'
lean --version
while read -r name;do
  echo "checking $name"
  lean -s 131072 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" >"$name.log" || { cat "$name.log"; exit 1; }
  cat "$name.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log"; then exit 2; fi
  leanchecker --verbose "$name" >"$name.replay" 2>&1 || { cat "$name.replay";exit 3; }
  test "$(cat "$name.replay")" = "replaying $name"
  cat "$name.replay"
done < "$root/order.txt"
echo 'kernel replay complete'
