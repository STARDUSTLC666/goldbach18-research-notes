import ForkWatch41
/-! Optimize equality tests on the fixed seven-state prefix. Four separate
finite counterexamples certify the necessity of every retained sample. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5000
namespace New18.Room.Fork41
open Orbit31
variable {P : ℕ → Prop} {i : ℕ}

def template (j : ℕ) : State :=
  if j=1 ∨ j=5 then .D else if j=6 then .O else .Q

/-- Test a chosen subset of the seven positions in QDQQQDO. -/
def sound (P : ℕ → Prop) := ∀ y : FullConf,
    (∀ j : ℕ, j<7 → P j → (run fullStep y j).1=template j) → firstLocked y 20

private def spoils (c : Conf) (i : ℕ) :=
  (∀ j : Fin 7, j.val≠i → (run step c j.val).s=template j.val) ∧
    (run step c 20).s≠.M

private lemma first_M (c : Conf) (j : ℕ) (h : firstLocked (readout c) (j+1)) :
    (run step c (j+1)).s=.M := by
  have b : (run fullStep (readout c) (j+1)).1=.M :=
    (entry_M ((first_iff_portal _ _).mp h)).1
  rw [←readout_run] at b
  exact b

private theorem force (h : sound P) (c : Conf) (u : spoils c i) : P i := by
  by_contra hp
  have a := h (readout c) (fun j l g => by
    have d : j≠i := fun e => hp (e ▸ g)
    rw [←readout_run]
    exact u.1 ⟨j,l⟩ d)
  exact u.2 (first_M c 19 a)

theorem optimal : sound P ↔ P 0 ∧ P 1 ∧ P 3 ∧ P 6 := by
  constructor
  · intro h
    refine ⟨force h ⟨.K,[true],true,[true,true]⟩ ?_,
      force h ⟨.Q,[true,true,true],true,[]⟩ ?_,
      force h ⟨.Q,[true,false,true],false,[]⟩ ?_,
      force h ⟨.Q,[true,true,true,false,true],false,[]⟩ ?_⟩
    all_goals unfold spoils;decide +kernel
  rintro ⟨a,b,c,d⟩ y g
  have e : signal y := ⟨g 0 (by decide) a,g 1 (by decide) b,
    g 3 (by decide) c,g 6 (by decide) d⟩
  exact forecast (x:=y) (t:=0) e

end New18.Room.Fork41
#print axioms New18.Room.Fork41.optimal
