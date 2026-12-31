import GoldbachDeficitFull
import GoldbachDeficitBudget

/-!
# An exponential bound for the cumulative deficit, normalized by the actual input size
-/

namespace DeficitMoment
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows DeficitMass DeficitDensity DeficitAverage DeficitRow DeficitLower DeficitFull
  DeficitBudget PrimeFamilies

def deficit (N m : ℕ) (U : Finset ℕ) := total (small N m) (thin U)
def score (N m : ℕ) (U : Finset ℕ) := exp (min (deficit N m U) (4*log (log N)) / 4)

theorem algebra {s X Y L M T : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ Y) (hl : 0 < L)
    (ht : T ≤ M) (hm : M ≤ 4 * log L + 1) (hh : M ≤ T+1)
    (h : s * exp (-(M/4)) ≤ X * exp (-(M/2)) + Y) :
    s * exp (T/4) ≤ X + 2 * L * exp (T/4) * Y := by
  have h₁ : exp (1/2) ≤ 2 := by
    have he := add_one_le_exp (-(1/2))
    rw [exp_neg] at he
    apply le_of_mul_le_mul_left _ (show 0 < (exp (1/2))⁻¹ by positivity)
    rw [inv_mul_cancel₀ (exp_pos _).ne']
    linarith
  have h₂ : exp (M/2) ≤ 2 * L * exp (T/4) := by
    refine (exp_le_exp.mpr (show M/2 ≤ (1/2 + log L) + T/4 by linarith)).trans ?_
    rw [exp_add,exp_add,exp_log hl]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hl.le) (exp_pos _).le
  have h₃ := mul_le_mul_of_nonneg_right h (exp_pos (M/2)).le
  rw [add_mul,mul_assoc,← exp_add,show -(M/4)+M/2=M/4 by ring,
    mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one,mul_comm Y] at h₃
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : T/4 ≤ M/4)) hs).trans
    (h₃.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₂ hy)))

theorem row {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ∀ r, (∀ n ∈ U, n % m = r) →
      (U.card:ℝ) * score N m U ≤ DeficitRow.price C N m +
        2 * log N * score N m U * (loss C N m + debris C N A U) := by
  filter_upwards [extend hc,ProfileSquares.asymptotics] with N he h
  intro D A hs ht U hU m hm r hr
  have hl := zero_lt_one.trans_le h.2.1
  have hll := h.2.2.1
  have hg : good (small N m) := (ClassLift.good_others _ _).sub (filter_subset _ _)
  obtain ⟨B,hi,h₁,h₂⟩ := trim hg (valid_thin U _) (by linarith : 0 ≤ 4 * log (log N))
  have hb := hg.sub hi
  have hv := valid_thin U B
  have hw := DeficitBudget.cost hll h.2.2.2.1 hi hv h₂
  have h₃ := he D A hs ht U hU m hm r hr B (hi.trans (filter_subset _ _)) _ hv hw
    (fun _ => 1) (fun _ _ => zero_le_one)
  have hy : 0 ≤ loss C N m + debris C N A U := by
    have := ProductLimit.nonnegative hc
    unfold loss SliceTail.err debris
    positivity
  have hm' : total B (thin U) ≤ total (small N m) (thin U) :=
    sum_le_sum_of_subset_of_nonneg hi fun p hp _ =>
      (range_share (hg p hp) (valid_thin U _ p hp)).1
  have h₄ : total B (thin U) ≤ min (total (small N m) (thin U)) (4*log (log N)) + 1 := by
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith)
  refine algebra (Nat.cast_nonneg _) hy hl h₁ h₂ h₄ ?_
  exact (bound hb (fun _ _ => Subset.refl _)).trans (h₃.trans
    (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (half hb hv)))
      (DeficitDual.price_nn hc h.2.1 m)) le_rfl))

end
end DeficitMoment
