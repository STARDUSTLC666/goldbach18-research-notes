import DirectAudit
import CoupleMarker41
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
  let movement := [`New18.Room.Flow41.entered, `New18.Room.Flow41.reset_box,
    `New18.Room.Flow41.Twin.synchronized, `New18.Room.Flow41.Twin.fixed,
    `New18.Room.Flow41.Twin.repaired, `New18.Room.Flow41.Twin.fork,
    `New18.Room.Flow41.twins, `New18.Room.Flow41.earliest_difference,
    `New18.Room.Flow41.invariant, `New18.Room.Flow41.crossed,
    `New18.Room.Flow41.snapshots, `New18.Room.Flow41.exact,
    `New18.Room.Flow41.locations, `New18.Room.Flow41.balance,
    `New18.Room.Flow41.schedule_of_tilts, `New18.Room.Flow41.copied,
    `New18.Room.Flow41.forced_by_shape, `New18.Room.Flow41.high_blank,
    `New18.Room.Flow41.Copy.ten, `New18.Room.Flow41.Copy.marker_mask]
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
