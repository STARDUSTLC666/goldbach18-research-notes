import Signal16
/-! Two control-state observations suffice. No access to the tape or
absolute head coordinate is needed by the observer. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
namespace TM17.Local16
open Bound16
open RowClock (Least)

def InState (t : ℕ) (s : Fin 16) := ∃ x, path16 t=some x ∧ x.1=s
def Mark (t : ℕ) := InState t 15 ∧ InState (t+2) 0

theorem twoLater {t : ℕ} {x : Config 16} (e : path16 t=some x)
    (q : x.1=15) : InState (t+2) 0 ↔ x.2 0=true ∧ x.2 (-1)=false := by
  obtain ⟨i,u⟩ := x
  change i=15 at q
  subst i
  have y : path16 (t+1) = some (if u 0 then (2:Fin 16) else 4,
      fun j : ℤ => if j+(-1)=0 then false else u (j+(-1))) := by
    change (path16 t).bind (step quotient16)=_
    rw [e,Option.bind_some]
    unfold step
    dsimp only
    by_cases g : u 0 = true <;> simp only [g] <;> rfl
  unfold InState
  change (∃ x, (path16 (t+1)).bind (step quotient16)=some x ∧ x.1=0) ↔
    u 0=true ∧ u (-1)=false
  rw [y,Option.bind_some]
  cases a : u 0 <;> cases b : u (-1) <;>
    simp [step,quotient16,b]

theorem tapeFree (t : ℕ) : Mark t ↔ Event t := by
  constructor
  · rintro ⟨⟨x,e,q⟩,h⟩
    exact ⟨x,e,q,(twoLater e q).mp h⟩
  · rintro ⟨x,e,q,z⟩
    exact ⟨⟨x,e,q⟩,(twoLater e q).mpr z⟩

theorem stateGoal :
    ((∃ t, Mark t) ↔ ∃ n, Bad n) ∧ (∀ t, Mark t → ∃ n, Bad n ∧ n≤2*t+4) := by
  simp only [tapeFree]
  exact localGoal

theorem firstMark {t : ℕ} (m : Mark t) (early : ∀ k, k<t → ¬Mark k) :
    ∃ n, Least n ∧ path16 (t+1)=some (display n) ∧ n^2+668 ≤ 4*t :=
  readOutput ⟨(tapeFree t).mp m,fun k h e => early k h ((tapeFree k).mpr e)⟩

end TM17.Local16
#print axioms TM17.Local16.tapeFree
#print axioms TM17.Local16.stateGoal
#print axioms TM17.Local16.firstMark
