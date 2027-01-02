import InferCluster
import Sample11
import Lean.Elab.Tactic.Basic
import Lean.Elab.Term
/-! The reader produces a proof expression. It does not add facts or
call any external solver. Each edge of the DAG is an application of
a theorem in InferRules. The Lean kernel checks the resulting term. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
namespace Infer105
structure Context where
  m : Table
  q : Q
  co : Consistent sample m q
  inj : ∀ i j, i<16 → j<16 → q i=q j → i=j
  surj : ∀ s, ∃ j, j<16 ∧ s=q j
  denial : ¬Classified m
  names : ∀ i, i<13 → q (16+anchors sample i)=q i
def box (x : Context) : Counter := ⟨sample,x.m,x.q,x.co,x.inj,x.surj,x.denial⟩
open Lean Elab Tactic

private def hvar (x y : ℕ) :=
  mkFVar ⟨Name.num `trace_hypothesis (16*x+y)⟩

private def edgeEq (p : Expr) (i j : ℕ) :=
  let v := mkApp (mkConst ``Counter.q) p
  mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Fin) (mkNatLit 16))
    (mkApp v (mkNatLit i)) (mkApp v (mkNatLit j))

private def ttProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def makeTraceProof (ctx p a : Expr) (input : String) : TacticM Expr := do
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
    | "K" => v := mkAppN (mkApp (mkConst (.str `Infer105 s!"cut{i}")) ctx) (ds.map fun y => y.2.2)
    | "H" => v := hvar i j
    | "A" => v := mkApp3 (c ``fixed) a (n j) ttProof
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
      v := mkApp2 (c ``empty) (n i) (n j)
      let mut index := 0
      for z in [:32] do
        let g := mkApp4 (c (if z==26 then ``missingSlot else ``normalSlot)) (n i) (n j) (n z) (n ds[index]!.1)
        let endPoint := if z==26 then ttProof else t (index+1)
        v := mkApp4 g ttProof v (t index) endPoint
        index := index + (if z==26 then 1 else 2)
      v := mkApp5 (c ``full) (n i) (n j) ttProof ttProof v
    | _ => throwError "Invalid proof node {x[0]!}"
    terms := terms.push (i,j,v)
  return terms.back!.2.2

elab "checkStaged " ctx:ident p:ident a:ident src:str : tactic => withMainContext do
  let k ← getFVarId ctx
  let h ← getFVarId p
  let b ← getFVarId a
  IO.FS.writeFile "stage.log" src.getString
  let input ← IO.FS.readFile src.getString
  let v ← makeTraceProof (mkFVar k) (mkFVar h) (mkFVar b) input
  closeMainGoal `checkStaged v
end Infer105
