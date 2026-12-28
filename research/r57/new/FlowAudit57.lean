import DirectAudit
import FlowGlobal57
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
  let movement := [`New18.Room.Flow57.every_length,
    `New18.Room.Flow57.dip_slot,
    `New18.Room.Flow57.dip_block,
    `New18.Room.Flow57.wave_trace,
    `New18.Room.Flow57.at_trial,
    `New18.Room.Flow57.at_wave,
    `New18.Room.Flow57.observed,
    `New18.Room.Flow57.occurrence,
    `New18.Room.Flow57.copies,
    `New18.Room.Flow57.many_special,
    `New18.Room.Flow57.cubic,
    `New18.Room.Flow57.repeat_bound,
    `New18.Room.Flow57.characterize,
    `New18.Room.Flow57.avoid_subcubic,
    `New18.Room.Flow57.shared,
    `New18.Room.Flow57.catalog_mirror,
    `New18.Room.Flow57.special_mirror,
    `New18.Room.Flow57.at_signal,
    `New18.Room.Flow57.paired,
    `New18.Room.Flow57.directions,
    `New18.Room.Flow57.costs]
  let targets := [`New18.Room.Flow57.cat_inc,
    `New18.Room.Flow57.spec_inc,
    `New18.Room.Flow57.wider,
    `New18.Room.Flow57.every_length,
    `New18.Room.Flow57.dip_trial,
    `New18.Room.Flow57.dip_block,
    `New18.Room.Flow57.step_dir,
    `New18.Room.Flow57.straight,
    `New18.Room.Flow57.dip_slot,
    `New18.Room.Flow57.bits_add,
    `New18.Room.Flow57.TraceBits.next,
    `New18.Room.Flow57.singleR,
    `New18.Room.Flow57.singleL,
    `New18.Room.Flow57.manyR,
    `New18.Room.Flow57.manyL,
    `New18.Room.Flow57.wave_trace,
    `New18.Room.Flow57.wave_form,
    `New18.Room.Flow57.pulse_size,
    `New18.Room.Flow57.wave_size,
    `New18.Room.Flow57.no_wrap,
    `New18.Room.Flow57.at_trial,
    `New18.Room.Flow57.inside,
    `New18.Room.Flow57.at_wave,
    `New18.Room.Flow57.bits_size,
    `New18.Room.Flow57.word_size,
    `New18.Room.Flow57.observed,
    `New18.Room.Flow57.after_drop,
    `New18.Room.Flow57.occurrence,
    `New18.Room.Flow57.branch_back,
    `New18.Room.Flow57.zeros,
    `New18.Room.Flow57.decode,
    `New18.Room.Flow57.frame,
    `New18.Room.Flow57.copies,
    `New18.Room.Flow57.special_label,
    `New18.Room.Flow57.many_special,
    `New18.Room.Flow57.extend_card,
    `New18.Room.Flow57.extend_sub,
    `New18.Room.Flow57.no_overlap,
    `New18.Room.Flow57.split_set,
    `New18.Room.Flow57.growth,
    `New18.Room.Flow57.accumulate,
    `New18.Room.Flow57.cubic,
    `New18.Room.Flow57.equal_word,
    `New18.Room.Flow57.old_config,
    `New18.Room.Flow57.repeat_bound,
    `New18.Room.Flow57.characterize,
    `New18.Room.Flow57.avoid_subcubic,
    `New18.Room.Flow57.old_time,
    `New18.Room.Flow57.new_time,
    `New18.Room.Flow57.shared,
    `New18.Room.Flow57.catalog_mirror,
    `New18.Room.Flow57.special_mirror,
    `New18.Room.Flow57.at_signal,
    `New18.Room.Flow57.retrieve,
    `New18.Room.Flow57.paired,
    `New18.Room.Flow57.directions,
    `New18.Room.Flow57.last_bit,
    `New18.Room.Flow57.ambiguity,
    `New18.Room.Flow57.covers,
    `New18.Room.Flow57.costs]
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
