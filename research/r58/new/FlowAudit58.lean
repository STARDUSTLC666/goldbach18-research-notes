import DirectAudit
import FlowEarly58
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
  let movement := [`New18.Room.Flow58.earlyAdvance,
    `New18.Room.Flow58.earlyWrap,
    `New18.Room.Flow58.first_inner,
    `New18.Room.Flow58.lead_blank,
    `New18.Room.Flow58.west_trial,
    `New18.Room.Flow58.west_entry,
    `New18.Room.Flow58.q_pass,
    `New18.Room.Flow58.down_visits,
    `New18.Room.Flow58.descend_end,
    `New18.Room.Flow58.merge_visits,
    `New18.Room.Flow58.good_visits,
    `New18.Room.Flow58.on_left,
    `New18.Room.Flow58.on_both,
    `New18.Room.Flow58.miss_visits,
    `New18.Room.Flow58.down_box,
    `New18.Room.Flow58.ledger,
    `New18.Room.Flow58.silent,
    `New18.Room.Flow58.stable,
    `New18.Room.Flow58.sensor,
    `New18.Room.Flow58.lifetime,
    `New18.Room.Flow58.successful,
    `New18.Room.Flow58.failed,
    `New18.Room.Flow58.source,
    `New18.Room.Flow58.overload,
    `New18.Room.Flow58.alarm,
    `New18.Room.Flow58.one_square,
    `New18.Room.Flow58.clocked,
    `New18.Room.Flow58.checkpoint,
    `New18.Room.Flow58.warning]
  let targets := [`New18.Room.Flow58.low_empty,
    `New18.Room.Flow58.outbound,
    `New18.Room.Flow58.via,
    `New18.Room.Flow58.final_step,
    `New18.Room.Flow58.pad,
    `New18.Room.Flow58.earlyAdvance,
    `New18.Room.Flow58.earlyWrap,
    `New18.Room.Flow58.first_inner,
    `New18.Room.Flow58.lead_blank,
    `New18.Room.Flow58.west_trial,
    `New18.Room.Flow58.west_entry,
    `New18.Room.Flow58.low_last,
    `New18.Room.Flow58.to_low,
    `New18.Room.Flow58.q_pass,
    `New18.Room.Flow58.core,
    `New18.Room.Flow58.launchC,
    `New18.Room.Flow58.tailR_visits,
    `New18.Room.Flow58.down_visits,
    `New18.Room.Flow58.descend_end,
    `New18.Room.Flow58.merge_visits,
    `New18.Room.Flow58.good_visits,
    `New18.Room.Flow58.on_left,
    `New18.Room.Flow58.on_both,
    `New18.Room.Flow58.miss_visits,
    `New18.Room.Flow58.charge_add,
    `New18.Room.Flow58.charge_idle,
    `New18.Room.Flow58.charge_mono,
    `New18.Room.Flow58.exact_charge,
    `New18.Room.Flow58.first_failed,
    `New18.Room.Flow58.first_success,
    `New18.Room.Flow58.down_box,
    `New18.Room.Flow58.ledger,
    `New18.Room.Flow58.spark_add,
    `New18.Room.Flow58.spark_mono,
    `New18.Room.Flow58.spark_idle,
    `New18.Room.Flow58.exact_spark,
    `New18.Room.Flow58.up_box,
    `New18.Room.Flow58.at_unit,
    `New18.Room.Flow58.ticks_pos,
    `New18.Room.Flow58.silent,
    `New18.Room.Flow58.stable,
    `New18.Room.Flow58.pulse_add,
    `New18.Room.Flow58.pulse_mono,
    `New18.Room.Flow58.sensor,
    `New18.Room.Flow58.lifetime,
    `New18.Room.Flow58.successful,
    `New18.Room.Flow58.failed,
    `New18.Room.Flow58.launch,
    `New18.Room.Flow58.source,
    `New18.Room.Flow58.overload,
    `New18.Room.Flow58.alarm,
    `New18.Room.Flow58.one_square,
    `New18.Room.Flow58.clocked,
    `New18.Room.Flow58.checkpoint,
    `New18.Room.Flow58.travel,
    `New18.Room.Flow58.warning]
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
