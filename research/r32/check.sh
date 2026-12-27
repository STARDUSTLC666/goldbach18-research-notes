#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
part="${1:-shift}"
case "$part" in shift|motion) ;; *) echo "Use shift or motion";exit 2;; esac
: "${LEAN_PATH:?Run with lake env bash or supply the pinned Mathlib LEAN_PATH}"
D=$(mktemp -d "${TMPDIR:-/tmp}/tm18-$part.XXXXXXXX")
printf 'Build %s\n' "$D"
ulimit -s 65536
export LEAN_PATH="$D:$LEAN_PATH"
export LEAN_NUM_THREADS=1
opts=()
if [[ "$part" == shift ]];then opts=(-DautoImplicit=false -DrelaxedAutoImplicit=false);fi
diff -u <(sort "$part/order.txt") <(for f in "$part"/*.lean; do basename "$f" .lean; done | sort)
while IFS= read -r m; do
  echo "checking $m"
  lean -j1 "${opts[@]}" -DwarningAsError=true \
    --root="$part" -o "$D/$m.olean" "$part/$m.lean" >"$D/$m.log" 2>&1 ||
    { head -c 2200 "$D/$m.log";exit 1; }
  if grep -E 'sorryAx|native_decide|ofReduceBool|error:|warning:' "$D/$m.log";then exit 1;fi
  cat "$D/$m.log"
done < "$part/order.txt"
if [[ "${REPLAY:-1}" == 1 ]];then
  while IFS= read -r m; do
    leanchecker --verbose "$m" >"$D/$m.replay" 2>&1 || { cat "$D/$m.replay";exit 1; }
    grep -Fx "replaying $m" "$D/$m.replay"
  done < "$part/order.txt"
fi
