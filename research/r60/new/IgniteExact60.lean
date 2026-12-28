import IgniteWheel60
/-! Failure at 25 even with arbitrarily long continuations. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Ignite60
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

theorem Progress.finish (u : Progress f) (hp : 1 ≤ p) (hq : 2 ≤ q) {z : Config 18}
    (r : run (board f) (pair 14 p q) n=some z) (stop : step (board f) z=none) :
    ∃ w : ℕ, z=output 0 (p+q+2*w) := by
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
  have h : reaches (board f) (pair 14 2 q) (output 0 (q+1+1)) :=
    reaches.trans d ⟨ticks f.1,by unfold ticks; split <;> decide,unit f (q+1)⟩
  obtain ⟨i,_,x⟩ := h
  obtain ⟨j,_,y⟩ := after (halt f _) x g
  obtain ⟨w,k⟩ := u.finish (p:=2+q) (q:=2) (by omega) le_rfl y (halt f _)
  have := Unit51.length_eq k
  omega

variable (s : Slot)
theorem firstMiss : ¬drops (rows s) 2 25 := by
  intro d
  exact (works s).progress.exclusive (q:=25) (by decide)
    ⟨((works s).updates 2 25 le_rfl (by decide)).1 (by decide +kernel),d⟩

def window (n : ℕ) : Prop :=
  ∀ p q, 2≤p → 2≤q → p≤n → q≤n →
    (p.Prime ∧ q.Prime → grows (rows s) p q) ∧
    (¬(p.Prime ∧ q.Prime) → drops (rows s) p q)

theorem maxWindow : IsGreatest {n | window s n} 24 := by
  refine ⟨fun _ _ h k i j => through24 s h k i j,?_⟩
  intro n good
  by_contra! h
  exact firstMiss s ((good 2 25 le_rfl (by decide) (by omega) (by omega)).2 (by decide +kernel))

end Goldbach18.Ignite60
#print axioms Goldbach18.Ignite60.firstMiss
#print axioms Goldbach18.Ignite60.maxWindow
