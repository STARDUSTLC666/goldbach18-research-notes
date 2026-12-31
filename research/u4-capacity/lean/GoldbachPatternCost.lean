import GoldbachPatternLaw

/-!
# Compare the Euler factors of all omitted primes with their joint probability

The loss is at most two, independently of the number and positions of the
omissions. The factor for p=2 is absent because N is even.
-/

namespace PatternCost
open Filter Finset Real PatternLaw PrimeFamilies ProfileDivisors EulerBounds
  OffsetSieve ClassParameters MaskCapacity
open scoped Classical
noncomputable section

theorem correction {N : ℕ} {J : Finset ℕ} (hn : 1 ≤ N) (hj : J ⊆ N.primesLE)
    (ht : ∀ p ∈ J, 3 ≤ p) : (∏ p ∈ J, corr (p-1)) ≤ 2 := by
  let f := fun p : ℕ => p - 1
  have hi : Set.InjOn f (J : Set ℕ) := by
    intro a ha b hb he
    have ha' := ht _ ha
    have hb' := ht _ hb
    change a-1=b-1 at he
    omega
  have hsub : J.image f ⊆ Icc 2 N := by
    apply image_subset_iff.mpr
    intro p hp
    have h₁ := ht p hp
    have h₂ := (Nat.mem_primesLE.mp (hj hp)).1
    unfold f
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hc (k : ℕ) (hk : k ∈ Icc 2 N) : 1 ≤ corr k := by
    have h : 2 ≤ (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    rw [corr,le_div_iff₀ (by nlinarith)]
    linarith
  calc
    _ = ∏ k ∈ J.image f, corr k := (prod_image hi).symm
    _ ≤ ∏ k ∈ Icc 2 N, corr k := prod_le_prod_of_subset_of_one_le₀ hsub
      (fun k hk => zero_le_one.trans (hc k (hsub hk))) (fun k hk _ => hc k hk)
    _ ≤ 2 := by rw [corr_prod hn,div_le_iff₀ (by positivity)]; linarith

theorem one_prime {p : ℕ} (hp : 3 ≤ p) :
    (1-chance p)*corr (p-1) = (factor p)⁻¹ := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  have h' : 0 < ((p:ℝ)-1)^2-1 := by nlinarith
  rw [chance,corr,factor,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
  field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
  ring

theorem avoid {N : ℕ} {J : Finset ℕ} (hn : 1 ≤ N) (hj : J ⊆ N.primesLE)
    (ht : ∀ p ∈ J, 3 ≤ p) : E (allowed N J) ≤ (E N.primesLE * 2) * miss J := by
  have h₁ : E (allowed N J) * E J = E N.primesLE := prod_sdiff hj
  have h₂ : miss J * (∏ p ∈ J, corr (p-1)) = (E J)⁻¹ := by
    rw [miss,← prod_mul_distrib,E,← prod_inv_distrib]
    exact prod_congr rfl fun p hp => one_prime (ht p hp)
  have hp : 0 < E J := zero_lt_one.trans_le (E_ge (fun _ h => (Nat.mem_primesLE.mp (hj h)).2))
  have hu : 0 < E N.primesLE := zero_lt_one.trans_le (E_ge (fun _ h => (Nat.mem_primesLE.mp h).2))
  calc
    _ = E N.primesLE * (E J)⁻¹ := by rw [← h₁,mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
    _ ≤ E N.primesLE * (miss J * 2) := by
      rw [← h₂]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (correction hn hj ht)
        (miss_pos ht).le) hu.le
    _ = _ := by ring

theorem small_le {N : ℕ} (h : 1 ≤ log (log N)) : small N ≤ level N := by
  have hp := zero_lt_one.trans_le h
  exact Nat.floor_mono (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left
    (Real.log_natCast_nonneg N) (by norm_num : (0:ℝ) < 16) (by linarith)))

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ q : ℕ, 1 ≤ q → ∀ W : Finset ℕ, legal N q W →
    ∀ H ⊆ W, E (allowed N (W \ H)) ≤ 64 * log N * miss (W \ H) := by
  filter_upwards [SingleDivisor.product_bound,ProfileSquares.asymptotics,range_bound hc]
    with N hh hn hr
  intro he q _ W hw H _
  have hy : small N ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact ((Nat.cast_le.mpr (small_le hn.2.2.1)).trans hr.2.1).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast hn.1) (by decide)⟩)
  have hsub : W \ H ⊆ N.primesLE :=
    sdiff_subset.trans (hw.1.trans (PrimeWindow.nested hy))
  have h₃ (p : ℕ) (hp : p ∈ W \ H) := three he hw p (Finset.mem_sdiff.mp hp).1
  refine (avoid hn.1 hsub h₃).trans (mul_le_mul_of_nonneg_right ?_ (miss_pos h₃).le)
  linarith only [hh]

end
end PatternCost
