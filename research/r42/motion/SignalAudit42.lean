import SignalWindow42
import Lean.Util.FoldConsts
/- Reproducible inspection only. This module exports no proof lemmas. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
open Lean Elab Command
namespace SignalAudit42
def traceSet (env : Environment) (root : Name) : CommandElabM NameSet := do
  let mut todo := [root]
  let mut s : NameSet := {}
  repeat
    let n :: ns := todo | break
    todo := ns
    if !s.contains n then
      s := s.insert n
      let some val := env.find? n | throwError "missing declaration {n}"
      for m in val.getUsedConstantsAsSet do
        if !s.contains m then todo := m :: todo
  return s

run_cmd do
  let checks := [`New18.GB, `New18.Represents, `New18.FirstBad, `New18.full_equivalence,
    `New18.actual_equivalence, `New18.Motion.alarm_iff, `New18.Tick.collision_iff,
    `New18.Tick.schedule, `New18.Tick.at_bad, `New18.Ordinary, `New18.ordinary_checked, `Nat.Prime,
    `New18.Orbit.Winning, `New18.Head.block, `New18.Tick.layer,
    `New18.Tick.scan, `New18.Tick.Prior, `New18.Tick.turn, `New18.Tick.layer_exact]
  let env ← getEnv
  let pureTape := [`New18.Room.Probe42.one_bit, `New18.Room.Probe42.exact_budget,
    `New18.Room.Probe42.localized_budget, `New18.Room.Probe42.probe_bound]
  for root in [`New18.Room.Probe42.probe_bound,
    `New18.Room.Probe42.enters,
    `New18.Room.Probe42.one_bit,
    `New18.Room.Probe42.corners,
    `New18.Room.Probe42.exact_budget,
    `New18.Room.Probe42.localized_budget,
    `New18.Room.Probe42.reachable_cost,
    `New18.Room.Probe42.genuine,
    `New18.Room.Probe42.artificial,
    `New18.Room.Probe42.shadow,
    `New18.Room.Probe42.Guard.fresh,
    `New18.Room.Probe42.interval,
    `New18.Room.Probe42.crossing,
    `New18.Room.Probe42.holes,
    `New18.Room.Probe42.incompatible_bounds,
    `New18.Room.Probe42.guard_iff,
    `New18.Room.Probe42.same_window] do
    let used ← traceSet env root
    let found := checks.filter fun n => used.contains n
    let motion := used.contains `New18.action
    logInfo m!"{root}   declarations={used.toList.length}   action={motion}   monitored={found}"
    unless found.isEmpty do throwError "unexpected dependency {found}"
    if motion == pureTape.contains root then throwError "incorrect action dependency at {root}"

end SignalAudit42
