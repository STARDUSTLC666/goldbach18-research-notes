import Socket56
import Disjoint51
/-! Growth is forced at first argument two exactly on primes.
The only global premise is progress to either numerical successor.
In particular the choice may depend on the whole pair. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Goldbach18.Port56
open Cross49
variable {f : Plug} {p q n : ℕ} {P : ℕ → Prop}

abbrev grows (f : Plug) (p q : ℕ) :=
  reaches (board f) (pair 14 p q) (pair 14 (p+q) 2)
abbrev drops (f : Plug) (p q : ℕ) :=
  reaches (board f) (pair 14 p q) (pair 14 (p-1) (q+1))
def Progress (f : Plug) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → grows f p q ∨ drops f p q

lemma Test.progress (h : Test f P) : Progress f := by
  intro p q hp hq
  have t := h.updates p q hp hq
  by_cases a : P p ∧ P q
  · exact Or.inl (t.1 a)
  exact Or.inr (t.2 a)

lemma rules_progress (h : pairRules (board f) 14) : Progress f := by
  intro p q hp hq
  have t := h p q hp hq
  by_cases a : p.Prime ∧ q.Prime
  · exact Or.inl (t.1 a)
  exact Or.inr (t.2 a)

theorem Progress.finish (u : Progress f) (hp : 1 ≤ p) (hq : 2 ≤ q) {z : Config 18}
    (r : run (board f) (pair 14 p q) n=some z) (stop : step (board f) z=none) :
    ∃ w : ℕ, z=output 17 (p+q+2*w) := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    rcases eq_or_lt_of_le hp with i|i
    · subst p
      have d := unit f q
      obtain ⟨j,_,g⟩ := after stop r d
      obtain ⟨l,e,_⟩ := after (halt f _) d r
      have : j=0 := by omega
      subst j
      exact ⟨0,by rw [show 1+q+2*0=q+1 by omega];exact (Option.some.inj g).symm⟩
    rcases u p q i hq with ⟨a,t,s⟩|⟨a,t,s⟩
    · obtain ⟨j,e,g⟩ := after stop r s
      obtain ⟨w,d⟩ := ih j (by omega) (by omega) le_rfl g
      exact ⟨w+1,by rw [show p+q+2*(w+1)=p+q+2+2*w by omega];exact d⟩
    obtain ⟨j,e,g⟩ := after stop r s
    obtain ⟨w,d⟩ := ih j (by omega) (by omega) (by omega) g
    rw [show p-1+(q+1)=p+q by omega] at d
    exact ⟨w,d⟩

theorem Progress.exclusive (u : Progress f) (hq : 2≤q) :
    ¬(grows f 2 q ∧ drops f 2 q) := by
  rintro ⟨⟨t,_,g⟩,d⟩
  have h : reaches (board f) (pair 14 2 q) (output 17 (q+1+1)) :=
    reaches.trans d ⟨6,by decide,unit f (q+1)⟩
  obtain ⟨i,_,x⟩ := h
  obtain ⟨j,_,y⟩ := after (halt f _) x g
  obtain ⟨w,k⟩ := u.finish (p:=2+q) (q:=2) (by omega) le_rfl y (halt f _)
  have := Unit51.length_eq k
  omega

def RightAtTwo (f : Plug) (q : ℕ) : Prop :=
  (q.Prime → grows f 2 q) ∧ (¬q.Prime → drops f 2 q)

theorem Test.exact (h : Test f P) (hq : 2≤q) :
    RightAtTwo f q ↔ (P 2 ∧ P q ↔ q.Prime) := by
  obtain ⟨a,b⟩ := h.updates 2 q le_rfl hq
  have dis := h.progress.exclusive hq
  constructor
  · rintro ⟨x,y⟩
    constructor
    · intro t
      by_contra v
      exact dis ⟨a t,y v⟩
    intro t
    by_contra v
    exact dis ⟨x t,b v⟩
  intro e
  exact ⟨fun t => a (e.mpr t),fun t => b (mt e.mp t)⟩

theorem Test.spec_iff (h : Test f P) :
    Spec (board f) 5 14 17 ↔ ∀ n, 2≤n → (P n ↔ n.Prime) := by
  have t (s : Spec (board f) 5 14 17) (j : ℕ) (hj : 2≤j) : P 2 ∧ P j ↔ j.Prime := by
    have k := s.rules 2 j le_rfl hj
    exact (h.exact hj).mp ⟨fun v => k.1 ⟨Nat.prime_two,v⟩,fun v => k.2 (fun w => v w.2)⟩
  constructor
  · intro s j hj
    have m := ((t s 2 le_rfl).mpr Nat.prime_two).1
    exact ⟨fun z => (t s j hj).mp ⟨m,z⟩,fun z => ((t s j hj).mpr z).2⟩
  intro e
  apply complete
  constructor
  · intro a l r q
    exact h.yes a l r ((e _ (by omega)).mpr q)
  intro a l r q
  exact h.no a l r (mt (e _ (by omega)).mp q)

end Goldbach18.Port56
#print axioms Goldbach18.Port56.Progress.exclusive
#print axioms Goldbach18.Port56.Test.exact
#print axioms Goldbach18.Port56.Test.spec_iff
