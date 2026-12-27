import ForkOpt41
import Lean.Util.FoldConsts
/- Reproducible inspection only. This module exports no proof lemmas. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
open Lean Elab Command
namespace ForkAudit41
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
  for root in [`New18.Room.Fork41.compulsory, `New18.Room.Fork41.reverse_sweep,
    `New18.Room.Fork41.word_lock, `New18.Room.Fork41.unique_hit,
    `New18.Room.Fork41.detect_iff, `New18.Room.Fork41.first_iff_hit,
    `New18.Room.Fork41.reconstruct, `New18.Room.Fork41.prior_sweep,
    `New18.Room.Fork41.straight_past, `New18.Room.Fork41.prune,
    `New18.Room.Fork41.signal_iff, `New18.Room.Fork41.watch_iff,
    `New18.Room.Fork41.repeat_iff_signal, `New18.Room.Fork41.optimal] do
    let used ← traceSet env root
    let found := checks.filter fun n => used.contains n
    logInfo m!"{root}   declarations={used.toList.length}   monitored={found}"
    unless found.isEmpty do throwError "unexpected dependency {found}"
    unless used.contains `New18.action do throwError "missing machine trace"

end ForkAudit41
