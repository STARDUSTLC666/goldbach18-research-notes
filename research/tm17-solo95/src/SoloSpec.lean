import SoloSeed
/-! One mark yields the unbounded search. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6300
namespace TM17.Solo
open Repeat (repeatAt)

theorem arrive (i : ℕ) (prev : ∀ j<i, Gold (6+2*j)) :
    ∃ t, run table seed t = some (row (6+2*i)) := by
  induction i with
  | zero => exact ⟨77,boot⟩
  | succ i ih =>
    obtain ⟨t,g⟩ := ih (fun j h => prev j (by omega))
    have step := (advance (by omega : 6≤6+2*i) (by omega) (prev i (by omega)) [] []).reaches
    rw [padding] at step
    obtain ⟨u,_,a⟩ := step
    refine ⟨t+u,?_⟩
    rw [run_add,g,Option.bind_some,a,show 6+2*(i+1)=6+2*i+2 by omega]
    rfl

theorem bound {i j : ℕ} (lt : i<j) (rep : run table seed i=run table seed j) :
    ∃ n, bad n ∧ n≤2*j+4 := by
  by_contra no
  let k := j
  have prev (u : ℕ) (h : u<k) : Gold (6+2*u) := by
    by_contra miss
    exact no ⟨6+2*u,⟨by omega,by omega,miss⟩,by unfold k at h;omega⟩
  obtain ⟨_,g⟩ := arrive k prev
  obtain ⟨_,_,a,b,h⟩ := span (6+2*k) (by omega)
  have := Repeat.speed support lt rep g a b
  unfold k at h
  omega

theorem exhaustive (none : ¬∃ t, repeatAt table seed t) : goldbach := by
  have full (i : ℕ) : Gold (6+2*i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨_,g⟩ := arrive i ih
      by_contra miss
      exact none ((failed (by omega : 6≤6+2*i) (by omega) miss [] []).repeat g)
  intro n hn he
  by_cases e : n=4
  · exact ⟨2,2,by omega,Nat.prime_two,Nat.prime_two⟩
  have g := full ((n-6)/2)
  rwa [show 6+2*((n-6)/2)=n by omega] at g

theorem repeating :
    (∃ t, repeatAt table seed t) ↔ ∃ n, bad n := by
  constructor
  · rintro ⟨t,i,lt,_,a,b⟩
    obtain ⟨n,h,_⟩ := bound lt (a.trans b.symm)
    exact ⟨n,h⟩
  rintro ⟨n,h,e,miss⟩
  by_contra no
  exact miss (exhaustive no n h e)

theorem criterion : Function.Injective (run table seed) ↔ goldbach := by
  constructor
  · intro inj
    apply exhaustive
    rintro ⟨j,i,lt,_,a,b⟩
    exact (Nat.ne_of_lt lt) (inj (a.trans b.symm))
  intro g i j e
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨n,⟨a,b,c⟩,_⟩ := bound h e
    exact (c (g n a b)).elim
  · exact h
  obtain ⟨n,⟨a,b,c⟩,_⟩ := bound h e.symm
  exact (c (g n a b)).elim
end TM17.Solo
#print axioms TM17.Solo.arrive
#print axioms TM17.Solo.repeating
#print axioms TM17.Solo.criterion
