import RepeatSpan
import CutPair
/-! Timed recurrence criterion for a search launched in a fixed finite
configuration. This is a separate predicate from halting. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Repeat

def bad (n : ℕ) := 4≤n ∧ 2∣n ∧ ¬Cut.hasPair n
def goldbach := ∀ n, 4≤n → 2∣n → Cut.hasPair n

variable {k : ℕ}

structure Search (m : Machine k) (seed : Config k) (row : ℕ → Config k → Prop) : Prop where
  init : row 6 seed
  support : inside seed 3 5
  span : ∀ {n x}, row n x → ∃ u v, x.2 u=true ∧ x.2 v=true ∧ v-u=(n : ℤ)+2
  advance : ∀ {n x}, row n x → Cut.hasPair n → ∃ y, reaches m x y ∧ row (n+2) y
  failed : ∀ {n x}, row n x → ¬Cut.hasPair n → cycleFrom m x

variable {m : Machine k} {x : Config k} {row : ℕ → Config k → Prop}
variable (S : Search m x row)
include S

theorem arrive (i : ℕ) (prev : ∀ r<i, Cut.hasPair (6+2*r)) :
    ∃ t y, run m x t=some y ∧ row (6+2*i) y := by
  induction i with
  | zero => exact ⟨0,x,rfl,S.init⟩
  | succ i ih =>
    obtain ⟨t,y,g,f⟩ := ih (fun r h => prev r (by omega))
    obtain ⟨z,⟨d,_,a⟩,r⟩ := S.advance f (prev i (by omega))
    exact ⟨t+d,z,by rw [run_add,g,Option.bind_some,a],
      by rwa [show 6+2*(i+1)=6+2*i+2 by omega]⟩

theorem bound {i j : ℕ} (lt : i<j) (rep : run m x i=run m x j) :
    ∃ n, bad n ∧ n≤2*j+4 := by
  by_contra no
  have prev (r : ℕ) (h : r<j) : Cut.hasPair (6+2*r) := by
    by_contra f
    exact no ⟨6+2*r,⟨by omega,by omega,f⟩,by omega⟩
  obtain ⟨_,_,g,f⟩ := arrive S j prev
  obtain ⟨_,_,a,b,h⟩ := S.span f
  have := speed S.support lt rep g a b
  omega

theorem exhaustive (h : ¬∃ j, repeatAt m x j) : goldbach := by
  have full (i : ℕ) : Cut.hasPair (6+2*i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨_,_,g,f⟩ := arrive S i ih
      by_contra b
      exact h ((S.failed f b).repeat g)
  intro n hn he
  by_cases e : n=4
  · exact ⟨2,2,Nat.prime_two,Nat.prime_two,by omega⟩
  have g := full ((n-6)/2)
  rwa [show 6+2*((n-6)/2)=n by omega] at g

theorem criterion :
    ((∃ t, repeatAt m x t) ↔ ∃ n, bad n) ∧
    (∀ t, repeatAt m x t → ∃ n, bad n ∧ n≤2*t+4) ∧
    (Function.Injective (run m x) ↔ goldbach) := by
  have timed (t) (h : repeatAt m x t) : ∃ n, bad n ∧ n≤2*t+4 := by
    obtain ⟨i,lt,_,a,b⟩ := h
    exact bound S lt (a.trans b.symm)
  refine ⟨⟨?_,?_⟩,timed,⟨?_,?_⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,b,_⟩ := timed t h
    exact ⟨n,b⟩
  · rintro ⟨n,h,e,b⟩
    by_contra no
    exact b (exhaustive S no n h e)
  · intro inject
    apply exhaustive S
    rintro ⟨j,i,lt,_,a,b⟩
    exact (Nat.ne_of_lt lt) (inject (a.trans b.symm))
  intro g i j e
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨n,⟨a,b,c⟩,_⟩ := bound S h e
    exact (c (g n a b)).elim
  · exact h
  obtain ⟨n,⟨a,b,c⟩,_⟩ := bound S h e.symm
  exact (c (g n a b)).elim

end TM17.Repeat
#print axioms TM17.Repeat.arrive
#print axioms TM17.Repeat.bound
#print axioms TM17.Repeat.criterion
