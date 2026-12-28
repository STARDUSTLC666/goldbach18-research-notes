import DirectAudit
import FlowReverse56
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
  let movement := [`New18.Room.Flow56.Cell.real,
    `New18.Room.Flow56.Cell.opening,
    `New18.Room.Flow56.Cell.prefix,
    `New18.Room.Flow56.Cell.endpoints,
    `New18.Room.Flow56.diagonal_first,
    `New18.Room.Flow56.Cell.first,
    `New18.Room.Flow56.Cell.mask,
    `New18.Room.Flow56.compare_rows,
    `New18.Room.Flow56.three,
    `New18.Room.Flow56.deep,
    `New18.Room.Flow56.panels,
    `New18.Room.Flow56.payment,
    `New18.Room.Flow56.large_clock,
    `New18.Room.Flow56.overtime,
    `New18.Room.Flow56.grids,
    `New18.Room.Flow56.before_alarm,
    `New18.Room.Flow56.Grid.record,
    `New18.Room.Flow56.Grid.spacing,
    `New18.Room.Flow56.R56time,
    `New18.Room.Flow56.measured,
    `New18.Room.Flow56.reverse,
    `New18.Room.Flow56.triggered]
  let targets := [`New18.Room.Flow56.Cell.real,
    `New18.Room.Flow56.Cell.opening,
    `New18.Room.Flow56.failed,
    `New18.Room.Flow56.diagonal,
    `New18.Room.Flow56.ordered,
    `New18.Room.Flow56.Cell.stops,
    `New18.Room.Flow56.Cell.follows,
    `New18.Room.Flow56.Cell.prefix,
    `New18.Room.Flow56.Cell.at_tip,
    `New18.Room.Flow56.Cell.extend,
    `New18.Room.Flow56.Cell.endpoints,
    `New18.Room.Flow56.diagonal_first,
    `New18.Room.Flow56.Cell.first,
    `New18.Room.Flow56.Cell.mask,
    `New18.Room.Flow56.compare_rows,
    `New18.Room.Flow56.three,
    `New18.Room.Flow56.sparse,
    `New18.Room.Flow56.counting,
    `New18.Room.Flow56.rare,
    `New18.Room.Flow56.deep,
    `New18.Room.Flow56.weight,
    `New18.Room.Flow56.numerous,
    `New18.Room.Flow56.panels,
    `New18.Room.Flow56.baseline,
    `New18.Room.Flow56.duration,
    `New18.Room.Flow56.tally,
    `New18.Room.Flow56.payment,
    `New18.Room.Flow56.parameters,
    `New18.Room.Flow56.above_log,
    `New18.Room.Flow56.large_clock,
    `New18.Room.Flow56.overtime,
    `New18.Room.Flow56.abundant,
    `New18.Room.Flow56.steady,
    `New18.Room.Flow56.coincide,
    `New18.Room.Flow56.reset,
    `New18.Room.Flow56.multiline,
    `New18.Room.Flow56.grids,
    `New18.Room.Flow56.before_alarm,
    `New18.Room.Flow56.Grid.record,
    `New18.Room.Flow56.Grid.spacing,
    `New18.Room.Flow56.separated,
    `New18.Room.Flow56.R56time,
    `New18.Room.Flow56.measured,
    `New18.Room.Flow56.between,
    `New18.Room.Flow56.reverse,
    `New18.Room.Flow56.triggered]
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
