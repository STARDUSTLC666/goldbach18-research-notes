#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp src/*.lean "$d"/
cd "$d"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
ulimit -s 65536
lean --version
python3 "$root/check.py" "$root/order.txt"
