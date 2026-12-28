#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
sha256sum --quiet -c SHA256SUMS
(cd ../tm17 && sha256sum --quiet -c SHA256SUMS)
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp ../tm17/src/Tape68.lean src/*.lean "$tmp"/
cd "$tmp"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
ulimit -s 65536
lean --version
while read -r name;do
  echo "checking $name"
  lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    "$name.lean" -o "$name.olean" 2>&1 | tee "$name.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log";then exit 1;fi
done < <(echo Tape68;cat "$root/order.txt")
while read -r name;do
  leanchecker --verbose "$name" 2>&1 | tee "$name.replay"
  test "$(cat "$name.replay")" = "replaying $name"
done < <(echo Tape68;cat "$root/order.txt")
