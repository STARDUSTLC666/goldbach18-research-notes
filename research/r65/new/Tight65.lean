import Unary65
/-! Matching unary classifiers. At N=24 the state for q=10 is the state
for q=4. At N=25 the state for q=22 is the state for q=6.
These are classifiers only, not complete Turing machine constructions. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 9000
namespace Goldbach18.Split65

variable {r N : ℕ}

/-- Advance through r numbered states, then return to the selected index. -/
def cycle (back x : Fin r) : Fin r :=
  if h : x.val+1<r then ⟨x.val+1,h⟩ else back

def state (back : Fin r) (q : ℕ) : Fin r :=
  (cycle back)^[q-2] ⟨0,Nat.zero_lt_of_lt back.isLt⟩

def answer (back : Fin r) (q : ℕ) : Prop :=
  ((state back q).val+2).Prime

instance (back : Fin r) (q : ℕ) : Decidable (answer back q) := by
  unfold answer;infer_instance

theorem automaton (back : Fin r) (N : ℕ) : Unary r N (answer back) := by
  refine ⟨state back,cycle back,fun x => (x.val+2).Prime,?_,fun _ _ _ => Iff.rfl⟩
  intro q l _
  unfold state
  rw [show q+1-2=q-2+1 by omega,Function.iterate_succ_apply']

def Fits (r N : ℕ) :=
  ∃ D, Unary r N D ∧ ∀ q, 2≤q → q≤N → (D q ↔ q.Prime)

lemma fits (back : Fin r)
    (test : ∀ q ∈ List.range (N+1), 2≤q → (answer back q ↔ q.Prime)) :
    Fits r N :=
  ⟨answer back,automaton back N,fun q l u => test q (List.mem_range.mpr (by omega)) l⟩

theorem close24 :
    state (2 : Fin 8) 4=state (2 : Fin 8) 10 ∧
    ∀ q ∈ List.range 25, 2≤q → (answer (2 : Fin 8) q ↔ q.Prime) := by
  decide +kernel

theorem close25 :
    state (4 : Fin 20) 6=state (4 : Fin 20) 22 ∧
    ∀ q ∈ List.range 26, 2≤q → (answer (4 : Fin 20) q ↔ q.Prime) := by
  decide +kernel

theorem tight24 : IsLeast {r : ℕ | Fits r 24} 8 := by
  refine ⟨fits (2 : Fin 8) close24.2,?_⟩
  rintro r ⟨D,a,g⟩
  exact need a g eight

theorem tight25 : IsLeast {r : ℕ | Fits r 25} 20 := by
  refine ⟨fits (4 : Fin 20) close25.2,?_⟩
  rintro r ⟨D,a,g⟩
  exact need a g twenty

end Goldbach18.Split65
#print axioms Goldbach18.Split65.automaton
#print axioms Goldbach18.Split65.fits
#print axioms Goldbach18.Split65.close24
#print axioms Goldbach18.Split65.close25
#print axioms Goldbach18.Split65.tight24
#print axioms Goldbach18.Split65.tight25
