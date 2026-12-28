#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Use the pinned R56 Mathlib environment}"
D="$(mktemp -d)"
ulimit -s 65536
export LEAN_NUM_THREADS=1
printf 'Building R67 in %s\n' "$D"
if [[ -z "${R66_BUILD:-}" ]];then
  REPLAY=0 bash ../r66/check.sh | tee "$D/base.log"
  R66_BUILD="$(sed -n 's/^Building R66 in //p' "$D/base.log" | head -n1)"
  if [[ -z "${R65_BUILD:-}" ]];then
    R65_BUILD="$(sed -n 's/^Building R65 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R64_BUILD:-}" ]];then
    R64_BUILD="$(sed -n 's/^Building R64 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R63_BUILD:-}" ]];then
    R63_BUILD="$(sed -n 's/^Building R63 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R62_BUILD:-}" ]];then
    R62_BUILD="$(sed -n 's/^Building R62 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R61_BUILD:-}" ]];then
    R61_BUILD="$(sed -n 's/^Building R61 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R60_BUILD:-}" ]];then
    R60_BUILD="$(sed -n 's/^Building R60 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R59_BUILD:-}" ]];then
    R59_BUILD="$(sed -n 's/^Building R59 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R58_BUILD:-}" ]];then
    R58_BUILD="$(sed -n 's/^Building R58 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R57_BUILD:-}" ]];then
    R57_BUILD="$(sed -n 's/^Building R57 in //p' "$D/base.log" | head -n1)"
  fi
  if [[ -z "${R56_BUILD:-}" ]];then
    R56_BUILD="$(sed -n 's/^Build //p' "$D/base.log" | head -n1)"
  fi
fi
: "${R56_BUILD:?Missing R56 cache}" "${R57_BUILD:?Missing R57 cache}"
test -s "$R66_BUILD/Result66.olean"
test -s "$R65_BUILD/Result65.olean"
test -s "$R64_BUILD/Result64.olean"
test -s "$R63_BUILD/Narrow63.olean"
test -s "$R62_BUILD/Coupled62.olean"
test -s "$R61_BUILD/SliceFinal61.olean"
test -s "$R60_BUILD/PatchOnes60.olean"
test -s "$R59_BUILD/DriftFour59.olean"
test -s "$R58_BUILD/DirectedCount58.olean"
test -s "$R57_BUILD/SweepTight57.olean"
test -s "$R56_BUILD/Split56.olean"
export LEAN_PATH="$D:$R66_BUILD:$R65_BUILD:$R64_BUILD:$R63_BUILD:$R62_BUILD:$R61_BUILD:$R60_BUILD:$R59_BUILD:$R58_BUILD:$R57_BUILD:$R56_BUILD:$LEAN_PATH"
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
