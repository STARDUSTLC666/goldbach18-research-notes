#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for p in branch zipper; do
  g++ -std=c++20 -O3 -Wall -Wextra "$p.cc" -o "$d/$p"
done
for i in 1 2 3 4; do
  "$d/branch" 64 "$i" <table.txt >"$d/p$i" 2>"$d/c$i"
  if [ "$i" != 4 ]; then diff -u "pass$i.txt" "$d/p$i"; else test ! -s "$d/p$i"; fi
done
diff -u counts4.log "$d/c4"
"$d/zipper" >"$d/independent"
diff -u independent.log "$d/independent"
echo "Both finite searches match."
