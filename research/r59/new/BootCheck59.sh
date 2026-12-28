#!/bin/bash
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for x in Block Pairs Erase; do
  g++ -O3 -std=c++17 "Boot${x}59.cpp" -o "$tmp/$x"
done
"$tmp/Block" 0 7 0 1 400000000 2
"$tmp/Block" 0 15 0 1 400000000 3
"$tmp/Pairs" 0 15 0 1 90000000 3
"$tmp/Erase" 1 1 0 0 400000000 2
python3 -B BootRecursive59.py
