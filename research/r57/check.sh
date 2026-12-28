#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use the pinned R56 Mathlib environment}"
D="$(mktemp -d)"
ulimit -s 65536
export LEAN_NUM_THREADS=1
printf 'Building R57 in %s\n' "$D"
if [[ -z "${R56_BUILD:-}" ]];then
  REPLAY=0 bash ../r56/check.sh | tee "$D/base.log"
  R56_BUILD="$(sed -n 's/^Build //p' "$D/base.log" | head -n1)"
fi
test -s "$R56_BUILD/Split56.olean"
export LEAN_PATH="$D:$R56_BUILD:$LEAN_PATH"
diff -u <(sort new/order.txt) <(for f in new/*.lean;do basename "$f" .lean;done|sort)
while IFS= read -r m;do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root=new -o "$D/$m.olean" "new/$m.lean" >"$D/$m.log" 2>&1 ||
    { head -c 2200 "$D/$m.log";exit 1; }
  if grep -E 'sorryAx|native_decide|ofReduceBool|error:|warning:' "$D/$m.log";then exit 1;fi
  echo "OK $m"
  cat "$D/$m.log"
done <new/order.txt
if [[ "${REPLAY:-1}" == 1 ]];then
  while IFS= read -r m;do
    leanchecker --verbose "$m" >"$D/$m.replay" 2>&1 || { cat "$D/$m.replay";exit 1; }
    grep -Fx "replaying $m" "$D/$m.replay"
  done <new/order.txt
fi
