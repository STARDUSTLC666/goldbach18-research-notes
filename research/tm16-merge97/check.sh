#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d "$PWD/check.XXXXXX")
trap 'rm -rf "$d"' EXIT
cp src/Merge16.lean "$d"
cd "$d"
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=1
ulimit -s 65536
lean --version
lean -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o Merge16.olean Merge16.lean | tee check.log
if grep -Eq 'sorryAx|ofReduceBool' check.log; then exit 2; fi
leanchecker --verbose Merge16 >replay 2>&1
cat replay
test "$(cat replay)" = 'replaying Merge16'
