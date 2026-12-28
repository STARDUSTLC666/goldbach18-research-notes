#!/usr/bin/env bash
# Run inside a Lean 4.36.0 + Mathlib environment. Use absolute LEAN_PATH entries.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
sha256sum --quiet -c SHA256SUMS
(cd ../tm17 && sha256sum --quiet -c SHA256SUMS)
cp ../tm17/src/*.lean src/*.lean "$tmp"/
cd "$tmp"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lean --version
while read -r name; do
  echo "checking $name"
  lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false \
    "$name.lean" -o "$name.olean" 2>&1 | tee "$name.log"
  if grep -Eq 'sorryAx|Lean\.ofReduceBool' "$name.log"; then
    echo "Unexpected axiom in $name" >&2
    exit 1
  fi
done < <(cat "$root/../tm17/order.txt" "$root/order.txt")
while read -r name; do
  leanchecker --verbose "$name" 2>&1 | tee "$name.replay"
  test "$(cat "$name.replay")" = "replaying $name"
done < <(cat "$root/../tm17/order.txt" "$root/order.txt")
echo "kernel replay complete"
