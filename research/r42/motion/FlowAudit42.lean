import DirectAudit
import Orbit42
import Lean.Util.FoldConsts
set_option autoImplicit false
set_option maxHeartbeats 30000000
open Lean Elab Command
run_cmd do
  let checks := [`New18.GB, `New18.Represents, `New18.FirstBad, `New18.full_equivalence,
    `New18.actual_equivalence, `New18.Motion.alarm_iff, `New18.Tick.collision_iff,
    `New18.Tick.schedule, `New18.Tick.at_bad, `New18.Ordinary, `New18.ordinary_checked, `Nat.Prime,
    `New18.Orbit.Winning, `New18.Head.block, `New18.Tick.layer,
    `New18.Tick.scan, `New18.Tick.Prior, `New18.Tick.turn, `New18.Tick.layer_exact]
  let env ← getEnv
  let movement := [`New18.Room.Flow42.Stable.exit_row,
    `New18.Room.Flow42.Stable.returned,
    `New18.Room.Flow42.cut_free,
    `New18.Room.Flow42.no_stride,
    `New18.Room.Flow42.finite_cut,
    `New18.Room.Flow42.eventual_edge,
    `New18.Room.Flow42.unavoidable,
    `New18.Room.Flow42.rectangle,
    `New18.Room.Flow42.stairs,
    `New18.Room.Flow42.no_left_summary,
    `New18.Room.Flow42.no_right_summary,
    `New18.Room.Flow42.uniform_failure,
    `New18.Room.Flow42.no_menu,
    `New18.Room.Flow42.middle_obstruction,
    `New18.Room.Flow42.inevitable_tilt,
    `New18.Room.Flow42.finite_actual,
    `New18.Room.Flow42.menu_iff,
    `New18.Room.Flow42.dichotomy,
    `New18.Room.Flow42.physical_P]
  for root in movement ++ [`New18.Room.Flow39.hit, `New18.full_equivalence] do
    let used ← DirectAudit.traceSet env root
    let found := checks.filter fun n => used.contains n
    let ts := used.toList.filter fun n => (`New18.Tick).isPrefixOf n
    logInfo m!"{root}   declarations={used.toList.length}   monitored={found}   tick={ts.length}"
    if root == `New18.full_equivalence then
      unless used.contains `Nat.Prime && used.contains `New18.GB && used.contains `New18.Represents do
        throwError "positive control failed"
    else if root == `New18.Room.Flow39.hit then
      unless used.contains `New18.Tick.schedule && used.contains `Nat.Prime do
        throwError "historical meter control failed"
    else
      unless found.isEmpty do throwError "unexpected dependency {found}"
      unless ts.isEmpty do throwError "clock dependency {ts}"
      if movement.contains root && !used.contains `New18.action then
        throwError "missing machine trace"
