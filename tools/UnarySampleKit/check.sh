#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use lake env bash check.sh}"
D="$(mktemp -d)"
ulimit -s 65536
export LEAN_PATH="$D:$LEAN_PATH" LEAN_NUM_THREADS=1
mkdir -p "$D"/{Examples,GoldbachCircleToolkit}
for f in GoldbachCircleToolkit/UnarySampleKit Examples/UnarySampleKitDemo;do
  lean --root=lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$D/$f.olean" "lean/$f.lean"
  leanchecker --verbose "${f//\//.}"
done
echo 'import Examples.UnarySampleKitDemo' >"$D/Report.lean"
awk '/^(def|theorem) /{print "#print axioms GoldbachCircleToolkit.UnarySample."$2}' lean/{GoldbachCircleToolkit/UnarySampleKit,Examples/UnarySampleKitDemo}.lean >>"$D/Report.lean"
lean -j1 "$D/Report.lean" | tee "$D/report.txt"
diff -u <(grep "^'GoldbachCircleToolkit" audit.txt) "$D/report.txt"
