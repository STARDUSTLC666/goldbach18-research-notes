import TimeSix
import Lean.Util.FoldConsts
/- Reproducible inspection only. This module exports no proof lemmas. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
open Lean Elab Command
namespace SixAudit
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
    `New18.Tick.schedule, `New18.Tick.at_bad, `New18.Ordinary, `New18.ordinary_checked]
  let env ← getEnv
  for root in [`New18.Room.Time32.local_six, `New18.Room.Time32.Short.visits_bound,
      `New18.Room.Time32.blank_six, `New18.Room.Time32.sparse_six, `New18.full_equivalence] do
    let used ← traceSet env root
    let found := checks.filter fun n => used.contains n
    logInfo m!"{root}   declarations={used.toList.length}   monitored={found}"
    if root == `New18.full_equivalence then
      unless used.contains `New18.GB && used.contains `New18.Represents do
        throwError "positive control failed"
    else
      unless found.isEmpty do throwError "unexpected dependency {found}"
      unless used.contains `New18.action do
        throwError "missing machine trace"

end SixAudit
