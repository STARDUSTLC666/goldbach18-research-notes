import GoldbachDeficitMoment

/-!
# The cost of a row and the fixed scale of the exceptional term
-/

namespace DeficitRate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitMoment DeficitRow DeficitFull DeficitLower DeficitBudget DeficitMass
  PrimeFamilies PairedAsymptotic

def coefficient (C : ℝ) := ProductJoint.coeff C + 2 * ProductLimit.allowance C
def cost (N m : ℕ) (U : Finset ℕ) : ℝ := (score N m U)⁻¹ / m.totient

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < coefficient C := by
  unfold coefficient ProductJoint.coeff ProductLimit.allowance ProductCosts.factor
  positivity

theorem bounds {N : ℕ} (hl : 1 ≤ log N) (m : ℕ) (U : Finset ℕ) :
    1 ≤ score N m U ∧ score N m U ≤ log N := by
  have hg : good (small N m) := (ClassLift.good_others _ _).sub (filter_subset _ _)
  have h₁ : 0 ≤ deficit N m U := sum_nonneg fun p hp =>
    (range_share (hg p hp) (valid_thin U _ p hp)).1
  constructor
  · exact Real.one_le_exp_iff.mpr (div_nonneg (le_min h₁ (mul_nonneg (by norm_num)
      (Real.log_nonneg hl))) (by norm_num))
  rw [score,← Real.le_log_iff_exp_le (zero_lt_one.trans_le hl)]
  linarith only [min_le_right (deficit N m U) (4*log (log N))]

theorem scales {N : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    (log N)^2 * SliceTail.err N ≤ CapacityUpper.sizeScale N ∧
    log N * SliceTail.err N ≤ scale N ∧
    CapacityUpper.sizeScale N * (log (log N)/log N) = scale N := by
  have hp := zero_lt_one.trans_le hl
  unfold SliceTail.err CapacityUpper.sizeScale scale
  refine ⟨?_,?_,?_⟩
  · field_simp
    exact le_mul_of_one_le_right (by positivity) hll
  · field_simp
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hll)
  field_simp

theorem price_estimate {C : ℝ} {N m : ℕ} {U : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) (hm : 1 ≤ m) :
    DeficitRow.price C N m + 2 * log N * score N m U * loss C N m ≤
      coefficient C * CapacityUpper.sizeScale N / m.totient := by
  have hp := zero_lt_one.trans_le hl
  have hφ : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have ha := ProductLimit.nonnegative hc
  have he : 0 ≤ SliceTail.err N := by unfold SliceTail.err; positivity
  have hs := (bounds hl m U).2
  have hv : 0 ≤ score N m U := zero_le_one.trans (bounds hl m U).1
  have h₁ : log N * score N m U * SliceTail.err N ≤ CapacityUpper.sizeScale N := by
    refine le_trans ?_ (scales hl hll).1
    rw [sq]
    gcongr
  rw [coefficient,add_mul,add_div]
  refine add_le_add le_rfl ?_
  rw [loss,← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (by positivity) hφ
    (Nat.cast_le.mpr (Nat.totient_le m))).trans (div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * ProductLimit.allowance C by positivity)]) hφ.le)

theorem local_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ∀ r, (∀ n ∈ U, n % m = r) →
      (U.card:ℝ) ≤ coefficient C * CapacityUpper.sizeScale N * cost N m U +
        2 * log N * debris C N A U := by
  filter_upwards [DeficitMoment.row hc,ProfileSquares.asymptotics] with N h hN
  intro D A hs ht U hU m hm r hr
  have he := h D A hs ht U hU m hm r hr
  have hi := price_estimate (U:=U) hc hN.2.1 hN.2.2.1 hm.1
  have hp := zero_lt_one.trans_le (bounds hN.2.1 m U).1
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,cost,show coefficient C * CapacityUpper.sizeScale N *
      ((score N m U)⁻¹ / m.totient) * score N m U =
        coefficient C * CapacityUpper.sizeScale N / m.totient by field_simp]
  linarith only [he,hi]

end
end DeficitRate
