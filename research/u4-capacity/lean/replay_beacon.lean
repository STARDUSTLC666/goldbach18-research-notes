/-
Replay U4 v39 into a single Lean kernel environment, starting from the v38 imports.
This executable is a verification tool and is separate from the theorem graph.
-/
import Lean

open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "No proof modules supplied"
  let parent := `GoldbachCensusGap
  let base ← importModules #[{ module := parent }] {} 0
  let mut env := base.toKernelEnv
  let mut loaded := #[parent, `Init]
  for arg in args do
    let name := arg.toName
    if loaded.contains name then throw <| IO.userError s!"Duplicate module {name}"
    let file ← findOLean name
    let mut paths := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let path := level.adjustFileName file
      if ← path.pathExists then paths := paths.push path
    let parts ← readModuleDataParts paths
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing module data for {name}"
    for entry in data.imports do
      if !loaded.contains entry.module then
        throw <| IO.userError s!"Unexpected import {entry.module} in {name}"
    if data.constants.size != data.constNames.size || data.constants.isEmpty then
      throw <| IO.userError s!"Empty or inconsistent module {name}"
    let mut table : Std.HashMap Name ConstantInfo := {}
    let mut count := 0
    for n in data.constNames, decl in data.constants do
      if n != decl.name || table.contains n then
        throw <| IO.userError s!"Bad declaration name {n}"
      if decl.isTheorem then
        if (env.find? n).isSome then throw <| IO.userError s!"Theorem already present {n}"
        count := count + 1
      table := table.insert n decl
    if count == 0 then throw <| IO.userError s!"No theorems in {name}"
    env ← env.replay table
    for decl in data.constants do
      if decl.isTheorem then
        let some actual := env.find? decl.name | throw <| IO.userError s!"Missing {decl.name}"
        if decl != actual then throw <| IO.userError s!"Changed theorem {decl.name}"
    loaded := loaded.push name
    IO.println s!"{name} {count} OK"
