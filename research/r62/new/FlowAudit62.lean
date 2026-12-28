import DirectAudit
import FlowTree62
import FlowSharp62
import FlowPhase62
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
  let movement := [`New18.Room.Flow62.optimal,
    `New18.Room.Flow62.adaptive,
    `New18.Room.Flow62.half,
    `New18.Room.Flow62.halfRate,
    `New18.Room.Flow62.Sparse.optimal,
    `New18.Room.Flow62.recover,
    `New18.Room.Flow62.identify,
    `New18.Room.Flow62.uniformStart]
  let targets := [`New18.Room.Flow62.sample_ok,
    `New18.Room.Flow62.witness0,
    `New18.Room.Flow62.witness61,
    `New18.Room.Flow62.witnessMid,
    `New18.Room.Flow62.witnessLate,
    `New18.Room.Flow62.first_rise,
    `New18.Room.Flow62.odd_after,
    `New18.Room.Flow62.choose,
    `New18.Room.Flow62.agreeOn,
    `New18.Room.Flow62.late,
    `New18.Room.Flow62.mismatch,
    `New18.Room.Flow62.must,
    `New18.Room.Flow62.packed,
    `New18.Room.Flow62.fourCount,
    `New18.Room.Flow62.lower,
    `New18.Room.Flow62.recognizesFour,
    `New18.Room.Flow62.optimal,
    `New18.Room.Flow62.within,
    `New18.Room.Flow62.follows,
    `New18.Room.Flow62.certificate,
    `New18.Room.Flow62.adaptive,
    `New18.Room.Flow62.adaptiveFour,
    `New18.Room.Flow62.parity,
    `New18.Room.Flow62.prev,
    `New18.Room.Flow62.half,
    `New18.Room.Flow62.sampled,
    `New18.Room.Flow62.future,
    `New18.Room.Flow62.once,
    `New18.Room.Flow62.allClear,
    `New18.Room.Flow62.reference,
    `New18.Room.Flow62.separate,
    `New18.Room.Flow62.minimal,
    `New18.Room.Flow62.small,
    `New18.Room.Flow62.update,
    `New18.Room.Flow62.zero,
    `New18.Room.Flow62.bound,
    `New18.Room.Flow62.below,
    `New18.Room.Flow62.first,
    `New18.Room.Flow62.backStep,
    `New18.Room.Flow62.prefixLength,
    `New18.Room.Flow62.read32,
    `New18.Room.Flow62.accurate,
    `New18.Room.Flow62.halfRate,
    `New18.Room.Flow62.Sparse.witness0,
    `New18.Room.Flow62.Sparse.witness31,
    `New18.Room.Flow62.Sparse.witnessMid,
    `New18.Room.Flow62.Sparse.witnessLate,
    `New18.Room.Flow62.Sparse.mismatch,
    `New18.Room.Flow62.Sparse.late,
    `New18.Room.Flow62.Sparse.agreeOn,
    `New18.Room.Flow62.Sparse.choose,
    `New18.Room.Flow62.Sparse.must,
    `New18.Room.Flow62.Sparse.packed,
    `New18.Room.Flow62.Sparse.fourCount,
    `New18.Room.Flow62.Sparse.lower,
    `New18.Room.Flow62.Sparse.recognizesFour,
    `New18.Room.Flow62.Sparse.optimal,
    `New18.Room.Flow62.recover,
    `New18.Room.Flow62.identify,
    `New18.Room.Flow62.delay,
    `New18.Room.Flow62.uniformStart]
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

#print axioms New18.Room.Flow62.optimal
