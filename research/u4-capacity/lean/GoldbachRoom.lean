import GoldbachRefill

/-!
# The cost of the smooth character estimates is little-o of the full tolerance
-/

namespace OrientedRepair
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent
open scoped Classical
noncomputable section

theorem room {C : ℕ → ℝ} {c : ℝ} (hu : ∀ᶠ N in atTop, C N ≤ c) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, K*tolerance (C N) N ≤ MaskCapacity.base N := by
  obtain ⟨m,hm⟩ := exists_nat_gt c
  filter_upwards [hu,power (m+3) K,grow.eventually (eventually_ge_atTop 1),
    grow₂.eventually (eventually_ge_atTop 1)] with N he hp hl hh
  have h₁ : L N ^ C N ≤ L N ^ m := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hl (he.trans hm.le)
  have hr : 0 ≤ root N := sqrt_nonneg _
  have h₂ : root N * root N = (N:ℝ) := mul_self_sqrt (Nat.cast_nonneg _)
  have h₃ : 0 < L N := zero_lt_one.trans_le hl
  change K*(root N*L N^C N) ≤ (N:ℝ)*ell N / L N^3
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hr) hk).trans ?_
  rw [le_div_iff₀ (by positivity)]
  rw [pow_add] at hp
  linarith only [mul_le_mul_of_nonneg_right hp hr,h₂,
    le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) hh]

theorem savings {C : ℕ → ℝ} (hg : grows C) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 15*H M N + 1 ≤ η*tolerance (C N) N := by
  let U := fun N => (1/2:ℝ)*C N
  have hu : grows U := by
    unfold grows at *
    simp only [U,mul_assoc]
    exact hg.const_mul_atTop (by norm_num)
  filter_upwards [MovingExponent.size M hu,hu.eventually (eventually_ge_atTop (1/η)),
    roots.eventually (eventually_ge_atTop 1),grow.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 10000] with N h hv he hl hn
  change 1/η ≤ U N * √(ell N) at hv
  change 1 ≤ √(ell N) at he
  have h₁ : 1/η ≤ ell N * U N := by
    have hh := le_mul_of_one_le_right (le_trans (by positivity) hv) he
    have hx := mul_self_sqrt (show 0 ≤ ell N by
      linarith [Real.one_le_sqrt.mp he])
    rw [mul_assoc (U N) (√(ell N)) (√(ell N)),hx,mul_comm (U N) (ell N)] at hh
    exact hv.trans hh
  have h₂ : 1 ≤ η * L N ^ U N := by
    rw [rpow_def_of_pos hl]
    have h₃ := h₁.trans (le_trans (by linarith : ell N*U N ≤ ell N*U N + 1)
      (add_one_le_exp _))
    exact (div_le_iff₀ hη).mp h₃ |>.trans_eq (mul_comm _ _)
  have h₃ : C N = U N + U N := by unfold U; ring
  have h₄ : 100 ≤ root N := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast hn
  have h₅ : 15*H M N + 1 ≤ tolerance (U N) N := by linarith only [h₄,h.1,h.2.1]
  change _ ≤ η*(root N*L N ^ C N)
  rw [h₃,Real.rpow_add hl]
  refine h₅.trans ?_
  change root N*L N^U N ≤ _
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ root N * L N ^ U N)]

end
end OrientedRepair
