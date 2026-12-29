#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
ulimit -s 131072
for f in Probe99 Limit99 Sharp99; do
  lean -j1 -s 131072 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$f.olean" "$f.lean"
  leanchecker --verbose "$f"
done
