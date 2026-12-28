import DirectAudit
import FlowLatch59
import Lean.Util.FoldConsts
set_option autoImplicit false
set_option maxHeartbeats 80000000
open Lean Elab Command
run_cmd do
  let checks := [`New18.GB, `New18.Represents, `New18.FirstBad, `New18.full_equivalence,
    `New18.actual_equivalence, `New18.Motion.alarm_iff, `New18.Tick.collision_iff,
    `New18.Tick.schedule, `New18.Tick.at_bad, `New18.Ordinary, `New18.ordinary_checked, `Nat.Prime,
    `New18.Orbit.Winning, `New18.Head.block, `New18.Tick.layer,
    `New18.Tick.scan, `New18.Tick.Prior, `New18.Tick.turn, `New18.Tick.layer_exact]
  let env ← getEnv
  let movement := [`New18.Room.Flow59.short_rise,
    `New18.Room.Flow59.no_later,
    `New18.Room.Flow59.entering,
    `New18.Room.Flow59.five,
    `New18.Room.Flow59.winning,
    `New18.Room.Flow59.marker,
    `New18.Room.Flow59.final_stamp,
    `New18.Room.Flow59.restored,
    `New18.Room.Flow59.recovery,
    `New18.Room.Flow59.first,
    `New18.Room.Flow59.finite_sample,
    `New18.Room.Flow59.no_clock,
    `New18.Room.Flow59.bounded_monitor,
    `New18.Room.Flow59.bounded_sample]
  let targets := [`New18.Room.Flow59.counted,
    `New18.Room.Flow59.two,
    `New18.Room.Flow59.unique,
    `New18.Room.Flow59.short_rise,
    `New18.Room.Flow59.no_later,
    `New18.Room.Flow59.entering,
    `New18.Room.Flow59.at_time,
    `New18.Room.Flow59.five,
    `New18.Room.Flow59.winning,
    `New18.Room.Flow59.marker,
    `New18.Room.Flow59.not_boot,
    `New18.Room.Flow59.online,
    `New18.Room.Flow59.stamp_iff,
    `New18.Room.Flow59.final_stamp,
    `New18.Room.Flow59.restored,
    `New18.Room.Flow59.finish_by,
    `New18.Room.Flow59.recovery,
    `New18.Room.Flow59.calm,
    `New18.Room.Flow59.loud,
    `New18.Room.Flow59.prior,
    `New18.Room.Flow59.first,
    `New18.Room.Flow59.finite_sample,
    `New18.Room.Flow59.no_clock,
    `New18.Room.Flow59.shifting,
    `New18.Room.Flow59.resetting,
    `New18.Room.Flow59.finite_state,
    `New18.Room.Flow59.bounded,
    `New18.Room.Flow59.lamp,
    `New18.Room.Flow59.bounded_monitor,
    `New18.Room.Flow59.bounded_sample]
  for root in targets ++ [`New18.Room.Flow39.hit, `New18.full_equivalence] do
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
