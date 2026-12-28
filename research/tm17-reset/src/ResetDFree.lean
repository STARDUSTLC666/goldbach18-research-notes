import ResetDBase
/-! # The three variable slots are never read
The invariant holds for an arbitrary infinite tape with entry B or D.
J can only follow a P0 move, which leaves a zero to its right. Thus
J1 can only enter Q on a zero, and the C row is inaccessible. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TM17.ResetD
variable (o : Slots) {x y : Config 17}

def emptySlots : Slots := ((none, none), none)

def Safe (x : Config 17) : Prop :=
  x.1≠2 ∧ (x.1=16 → x.2 0=false) ∧ (x.1=9 → x.2 1=false)

private theorem cases17 : ∀ s : Fin 17,
    s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by decide +kernel

private theorem safeAction (s : Fin 17) (b : Bool) (notC : s≠2) (notQ1 : s=16 → b=false) :
    act (table o) s b=act (table emptySlots) s b := by
  rcases cases17 s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;>
    first | rfl | contradiction

theorem sameStep (g : Safe x) : step (table o) x=step (table emptySlots) x := by
  unfold step
  have eq := safeAction o x.1 (x.2 0) g.1 g.2.1
  unfold act at eq
  simp only [eq]

private theorem incoming : ∀ (s : Fin 17) (b : Bool),
    match act (table emptySlots) s b with
    | none => True
    | some (w,d,t) => t≠2 ∧ (t=16 → s=9 ∧ d=true) ∧ (t=9 → d=false ∧ w=false) := by
  intro s b
  rcases cases17 s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> simp only [act,table,emptySlots,Bool.false_eq_true,ite_false,ite_true] <;> decide

theorem preserved (g : Safe x) (move : step (table emptySlots) x=some y) : Safe y := by
  obtain ⟨⟨w,d,t⟩,action,rfl⟩ := Option.map_eq_some_iff.mp move
  have data := incoming x.1 (x.2 0)
  unfold act at data
  rw [action] at data
  change t≠2 ∧ (t=16 → x.1=9 ∧ d=true) ∧ (t=9 → d=false ∧ w=false) at data
  refine ⟨data.1,?_,?_⟩
  · intro eq
    obtain ⟨atJ,rfl⟩ := data.2.1 eq
    exact g.2.2 atJ
  · intro eq
    obtain ⟨rfl,rfl⟩ := data.2.2 eq
    rfl

theorem sameRun (g : Safe x) (t : ℕ) :
    run (table o) x t=run (table emptySlots) x t ∧
    ∀ z, run (table o) x t=some z → Safe z := by
  induction t with
  | zero =>
    refine ⟨rfl,fun z h => ?_⟩
    rw [←Option.some.inj h]
    exact g
  | succ t ih =>
    change (run (table o) x t).bind (step (table o)) =
        (run (table emptySlots) x t).bind (step (table emptySlots)) ∧
      ∀ z, (run (table o) x t).bind (step (table o))=some z → Safe z
    rw [←ih.1]
    cases h : run (table o) x t with
    | none => exact ⟨rfl,fun z e => by contradiction⟩
    | some v =>
      have hg := ih.2 v h
      rw [Option.bind_some,Option.bind_some,sameStep o hg]
      exact ⟨rfl,fun _ e => preserved hg e⟩

theorem allInputs (f : ℤ → Bool) (s : Fin 17) (entry : s=1 ∨ s=3) (t : ℕ) :
    run (table o) (s,f) t=run (table emptySlots) (s,f) t := by
  refine (sameRun o ?_ t).1
  change s≠2 ∧ (s=16 → f 0=false) ∧ (s=9 → f 1=false)
  exact ⟨by omega,fun _ => by omega,fun _ => by omega⟩

end TM17.ResetD
#print axioms TM17.ResetD.sameStep
#print axioms TM17.ResetD.preserved
#print axioms TM17.ResetD.sameRun
#print axioms TM17.ResetD.allInputs
