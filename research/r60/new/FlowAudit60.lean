import DirectAudit
import FlowWatch60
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
  let movement := [`New18.Room.Flow60.Local.next_pair,
    `New18.Room.Flow60.source,
    `New18.Room.Flow60.four_table,
    `New18.Room.Flow60.trace_four,
    `New18.Room.Flow60.pinpoint,
    `New18.Room.Flow60.locate,
    `New18.Room.Flow60.earliest,
    `New18.Room.Flow60.gap,
    `New18.Room.Flow60.hold_four,
    `New18.Room.Flow60.silence,
    `New18.Room.Flow60.word,
    `New18.Room.Flow60.identifies,
    `New18.Room.Flow60.forces,
    `New18.Room.Flow60.yields_trigger,
    `New18.Room.Flow60.exact,
    `New18.Room.Flow60.at_most_one,
    `New18.Room.Flow60.forbidden,
    `New18.Room.Flow60.four_samples,
    `New18.Room.Flow60.correct,
    `New18.Room.Flow60.uniform]
  let targets := [`New18.Room.Flow60.Local.join,
    `New18.Room.Flow60.Local.second_away,
    `New18.Room.Flow60.Local.into,
    `New18.Room.Flow60.Local.back,
    `New18.Room.Flow60.Local.west,
    `New18.Room.Flow60.Local.east,
    `New18.Room.Flow60.Local.rewind,
    `New18.Room.Flow60.Local.second,
    `New18.Room.Flow60.Local.rewind_right,
    `New18.Room.Flow60.Local.closePair,
    `New18.Room.Flow60.Local.descend,
    `New18.Room.Flow60.Local.merge,
    `New18.Room.Flow60.Local.down,
    `New18.Room.Flow60.Local.up,
    `New18.Room.Flow60.Local.scanned,
    `New18.Room.Flow60.Local.open_scan,
    `New18.Room.Flow60.Local.shut_scan,
    `New18.Room.Flow60.Local.next_pair,
    `New18.Room.Flow60.lift_next,
    `New18.Room.Flow60.track,
    `New18.Room.Flow60.source,
    `New18.Room.Flow60.four_table,
    `New18.Room.Flow60.rises,
    `New18.Room.Flow60.moves,
    `New18.Room.Flow60.trace_four,
    `New18.Room.Flow60.readout_at,
    `New18.Room.Flow60.pinpoint,
    `New18.Room.Flow60.locate,
    `New18.Room.Flow60.slow,
    `New18.Room.Flow60.wait_four,
    `New18.Room.Flow60.least_time,
    `New18.Room.Flow60.earliest,
    `New18.Room.Flow60.gap,
    `New18.Room.Flow60.two_table,
    `New18.Room.Flow60.turn,
    `New18.Room.Flow60.hold_four,
    `New18.Room.Flow60.burst_iff,
    `New18.Room.Flow60.silence,
    `New18.Room.Flow60.word,
    `New18.Room.Flow60.identifies,
    `New18.Room.Flow60.forces,
    `New18.Room.Flow60.yields_trigger,
    `New18.Room.Flow60.exact,
    `New18.Room.Flow60.at_most_one,
    `New18.Room.Flow60.forbidden,
    `New18.Room.Flow60.four_samples,
    `New18.Room.Flow60.bounded,
    `New18.Room.Flow60.idle,
    `New18.Room.Flow60.onset,
    `New18.Room.Flow60.growth,
    `New18.Room.Flow60.recognizes,
    `New18.Room.Flow60.correct,
    `New18.Room.Flow60.uniform]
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
