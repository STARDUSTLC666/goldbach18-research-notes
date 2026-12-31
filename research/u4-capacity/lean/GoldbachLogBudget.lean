import GoldbachPrefix

/-!
# A bounded harmonic cost for raising weights below a moving cutoff
-/

namespace LogBudget
open Filter Finset Real PrimeFamilies FactorLoss PrimeBand
open scoped Classical
noncomputable section

theorem mertens :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → W (primes (exp t)) ≤ M * t := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp logsum_le
  let Y := max X 2
  have hY : 2 ≤ Y := le_max_right _ _
  have hu : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hw : 0 ≤ W (primes Y) := sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  let M := max 3 (W (primes Y) / Real.log 2)
  have hm : 3 ≤ M := le_max_left _ _
  have hm' : 0 ≤ M := by linarith
  refine ⟨M,hm',fun t ht => ?_⟩
  rcases le_or_gt Y (exp t) with h|h
  · have h₁ := hX _ ((le_max_left _ _).trans h)
    rw [Real.log_exp] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right hm ht)
  by_cases h₂ : 2 ≤ exp t
  · have hsub : primes (exp t) ⊆ primes Y :=
      PrimeWindow.nested (Nat.floor_mono h.le)
    have hlt := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr h₂
    have h₃ : W (primes Y) ≤ M * Real.log 2 := (div_le_iff₀ hu).mp (le_max_right _ _)
    refine le_trans ?_ (h₃.trans (mul_le_mul_of_nonneg_left hlt hm'))
    exact sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h₀ : primes (exp t) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have hp' := (mem_primes (exp_pos t).le).mp hp
    exact h₂ (le_trans (by exact_mod_cast hp'.2.two_le) hp'.1)
  rw [h₀,W,sum_empty]
  exact mul_nonneg hm' ht

def ratio (N j p : ℕ) : ℝ :=
  if j * Real.log p ≤ Real.log N then j * Real.log p / Real.log N else 0

theorem limits {N : ℕ} (hl : 0 < Real.log N) (j p : ℕ) :
    ratio N j p ∈ Set.Icc (0:ℝ) 1 := by
  unfold ratio
  split
  · rename_i h
    exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) hl.le,
      (div_le_one hl).mpr h⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem uniform :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 0 < Real.log N → ∀ j : ℕ,
      (∑ p ∈ N.primesLE, ratio N j p / ((p:ℝ) - 1)) ≤ M := by
  obtain ⟨M,hm,hW⟩ := mertens
  refine ⟨2*M,by positivity,fun N hl j => ?_⟩
  by_cases hj : j = 0
  · simp [ratio,hj,hm]
  have hj' : (0:ℝ) < j := by positivity
  let t := Real.log N / j
  have ht : 0 < t := by unfold t; positivity
  let S := N.primesLE.filter fun p : ℕ => j * Real.log p ≤ Real.log N
  have hsub : S ⊆ primes (exp t) := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp h₁).2
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    exact (mem_primes (exp_pos t).le).mpr ⟨(Real.log_le_iff_le_exp hp').mp
      ((le_div_iff₀ hj').mpr (by rwa [mul_comm])),hpr⟩
  have hs : W S ≤ M * t :=
    (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log p / (p:ℝ)) hsub
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans (hW t ht.le)
  calc
    _ = ∑ p ∈ S, ratio N j p / ((p:ℝ)-1) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro p hp hn
      have h : ¬j * Real.log p ≤ Real.log N := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
      simp [ratio,h]
    _ ≤ (2 / t) * W S := by
      rw [W,mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp h₁).2.two_le
      have hp₀ : 1 < (p:ℝ) := by linarith
      rw [ratio,ite_eq_left h₂,show (j:ℝ) * Real.log p / Real.log N = Real.log p / t by
        unfold t; field_simp]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hp' (Real.log_natCast_nonneg p)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 / t)).trans_eq (by field_simp)

end
end LogBudget
