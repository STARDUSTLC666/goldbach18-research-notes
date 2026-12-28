#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use lake env bash check.sh}"
D="$(mktemp -d)"
printf 'Build %s\n' "$D"
ulimit -s 65536
export LEAN_PATH="$D:$LEAN_PATH" LEAN_NUM_THREADS=1
mkdir "$D/src"
tar -xJf dependencies.tar.xz -C "$D/src"
cp base/*.lean new/*.lean "$D/src/"
diff -u <(sort order.txt) <(for f in "$D/src"/*.lean;do basename "$f" .lean;done |sort)
diff -u <(sort new/order.txt) <(for f in new/*.lean;do basename "$f" .lean;done |sort)
while IFS= read -r m; do
  opts=()
  if grep -Fxq "$m" new/order.txt; then
    opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
  fi
  echo "checking $m"
  lean -j1 "${opts[@]}" --root="$D/src" -o "$D/$m.olean" "$D/src/$m.lean" >"$D/$m.log" 2>&1 ||
    { head -c 2200 "$D/$m.log";exit 1; }
  if grep -E 'sorryAx|native_decide|ofReduceBool|error:|warning: declaration uses' "$D/$m.log";then exit 1;fi
  cat "$D/$m.log"
done < order.txt
if [[ "${REPLAY:-1}" == 1 ]];then
  while IFS= read -r m; do
    leanchecker --verbose "$m" >"$D/$m.replay" 2>&1 || { cat "$D/$m.replay";exit 1; }
    grep -Fx "replaying $m" "$D/$m.replay"
  done < new/order.txt
fi
