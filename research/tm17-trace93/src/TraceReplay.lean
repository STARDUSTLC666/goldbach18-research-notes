import TraceRules
import Lean.Elab.Tactic.Basic
import Lean.Elab.Term
/-! The reader produces a proof expression. It does not add facts or
call any external solver. Each edge of the DAG is an application of
a theorem in TraceRules. The Lean kernel checks the resulting term. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace TM17.Trace93
open Lean Elab Tactic

private def hvar (x y : ℕ) :=
  mkFVar ⟨Name.num `trace_hypothesis (17*x+y)⟩

private def edgeEq (p : Expr) (i j : ℕ) :=
  let v := mkApp (mkConst ``Counter.q) p
  mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Fin) (mkNatLit 17))
    (mkApp v (mkNatLit i)) (mkApp v (mkNatLit j))

private def ttProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def makeTraceProof (p a : Expr) (k : ℕ) (input : String) : TacticM Expr := do
  let c := fun id => mkApp (mkConst id) p
  let n := mkNatLit
  let mut terms : Array (ℕ × ℕ × Expr) := #[]
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    let x := (line.splitOn " ").toArray
    let i := x[1]!.toNat!
    let j := x[2]!.toNat!
    let ds := (x.extract 3 x.size).map fun z =>
      if z=="-1" then (0,0,mkConst ``True.intro) else terms[z.toNat!]!
    let t := fun z : ℕ => ds[z]!.2.2
    let mut v := mkConst ``True.intro
    match x[0]! with
    | "H" => v := hvar i j
    | "A" => v := mkApp4 (c ``fixed) (n k) a (n j) ttProof
    | "I" => v := mkApp4 (c ``prior) (n k) a (n (i-17)) ttProof
    | "S" => v := mkApp3 (c ``backward) (n j) (n i) (t 0)
    | "T" =>
      v := mkApp5 (c ``chain) (n i) (n ds[1]!.1) (n j) (t 0) (t 1)
    | "N" => v := mkApp4 (c ``follow) (n (i-1)) (n (j-1)) ttProof (t 0)
    | "F" => v := mkApp4 (c ``fail) (n i) (n j) ttProof (t 0)
    | "X" =>
      v := .lam `hyp (edgeEq p i j) ((t 0).abstract #[hvar i j]) .default
    | "B" => v := mkAppN (mkApp (c ``splitAll) (n i)) (ds.map fun y => y.2.2)
    | "U" => v := mkAppN (mkApp2 (c ``merge) (n i) (n j)) (ds.map fun y => y.2.2)
    | "L" =>
      v := c ``empty
      for z in [:34] do
        v := mkApp5 (c ``addSlot) (n z) (n ds[z]!.1) ttProof v (t z)
      v := mkApp (c ``full) v
    | "P" =>
      let b := if ds[2]!.2.1==1 then mkConst ``Bool.true else mkConst ``Bool.false
      v := mkApp (c ``start) b
      for z in [:208] do
        v := mkApp4 (c ``record) b (n z) v (t z)
      v := mkApp2 (c ``Counter.exclude) b v
    | _ => throwError "Invalid proof node {x[0]!}"
    terms := terms.push (i,j,v)
  return terms.back!.2.2

elab "replay_trace " p:ident a:ident k:num src:str : tactic => withMainContext do
  let h ← getFVarId p
  let b ← getFVarId a
  let input ← IO.FS.readFile src.getString
  let v ← makeTraceProof (mkFVar h) (mkFVar b) k.getNat input
  closeMainGoal `replay_trace v
end TM17.Trace93
