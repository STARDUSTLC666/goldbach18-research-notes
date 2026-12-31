import GoldbachOffsetRows

/-!
# The cost of a general progression of modulus up to X squared

Keep the actual Euler product of the auxiliary target. This will charge
the primes excluded from the complementary factor pattern.
-/

namespace OffsetEnergy
open Finset Filter Real PrimeFamilies SieveDiagonal MaskedTarget MaskCapacity
  EulerBounds SemiprimeReduction ClassParameters ClassBand MarkedUniform
  ProfileDivisors ProfileTransfer ClassCapacity PairedAsymptotic
open scoped Classical
noncomputable section

theorem range_bound {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (level N:ℝ)^2 ≤ lower (C+1) N ∧
      (level N:ℝ)^2 ≤ Real.sqrt N ∧ (level N:ℝ) ≥ 1 := by
  filter_upwards [ProfileSquares.asymptotics,scale_bound (C+1)] with N h hb
  have hn := h.1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (positives h.2.2.1).1
  have hw := level_power hn
  exact ⟨(pow_le_pow_right₀ hx (by decide : 2 ≤ 4)).trans
    (wide_cut (show 0 ≤ C+1 by positivity) h.2.1 hw hb),
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 8)).trans hw,hx⟩

theorem overhead :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 →
      Real.sqrt N * ((levelZ N ^ 2:ℕ):ℝ)^4 ≤ base N / m := by
  filter_upwards [levels,ProfileSquares.asymptotics] with N h ht
  intro m hm hle
  obtain ⟨_,hq,hw,_⟩ := h
  obtain ⟨hn,hl,hll,_⟩ := ht
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (positives hll).1
  have hp := zero_lt_one.trans_le hl
  have h₁ : (Real.log N)^3 ≤ (level N:ℝ)^2 := (pow_le_pow_right₀ hl
    (by decide : 3 ≤ 5)).trans (hw.trans (le_self_pow₀ hx (by decide)))
  have hm' : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hle
  rw [le_div_iff₀ (by positivity),base,le_div_iff₀ (by positivity)]
  calc
    _ ≤ Real.sqrt N * (level N:ℝ)^4 * (level N:ℝ)^2 * (level N:ℝ)^2 := by gcongr
    _ = Real.sqrt N * (level N:ℝ)^8 := by ring
    _ ≤ Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_left (level_power hn) (Real.sqrt_nonneg _)
    _ ≤ N * Real.log (Real.log N) := by
      rw [Real.mul_self_sqrt (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hll

theorem weighted_all {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ hz : 1 ≤ levelZ N, ∀ U : ℕ, N ≤ U → ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 →
    ∀ S : Finset ℕ, ∀ M : ℕ, ∀ hM : Auxiliary N (levelZ N) S M,
    ∀ k : PeriodicSieve.Kernel ((levelZ N)^2), k.energy = ((coeffs hM.even hz).kernel M).energy →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
    (∑ a ∈ balanced C N A, SliceKernel.weighted U m k a) ≤
      coeff C * base N * P M / m := by
  obtain ⟨K,_,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [ProfileSquares.asymptotics,eventually_gt_atTop 1,levels,range_bound hC,
    CapacityUpper.lower_wide (C+1), (CapacityUpper.lower_grows (C+1)).eventually (eventually_ge_atTop K),
    mass_uniform,overhead] with N h hn hv hr hwide hy hmass htail
  intro hz U hu m hm hle S M hM k hk A ha
  have hl := h.2.1
  have hll := h.2.2.1
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl' := zero_lt_one.trans_le hl
  have hb := base_nonneg hl
  have h₁ : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hle
  have h₂ : ((levelZ N ^ 2:ℕ):ℝ) ≤ level N := Nat.cast_le.mpr hv.2.1
  let B := P M
  have hge : 1 ≤ B := ClassParameters.one _
  have hfactor : P M ≤ B := le_rfl
  have h₂' := h₂.trans (le_self_pow₀ hr.2.2 (by decide : 2 ≠ 0))
  have hE : ((coeffs hM.even hz).kernel M).energy ≤ 2097152 * B / (Real.log N)^2 := by
    refine (FiniteEnergy.Diagonal.bound (diagonal hM.even hz)).trans ?_
    have hm' := SieveFamily.total_pos hM.even hz
    rw [diagonal_mass,div_le_div_iff₀ hm' (sq_pos_of_pos hl'),one_mul]
    refine (hmass.2 M (h.1.trans hM.ge) hM.even).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor (by norm_num)) hm'.le
  have h₃ := OffsetRows.sum_rows hu hm (h₁.trans hr.1) (h₂'.trans hr.1)
    (h₁.trans hr.2.1) hl hwide ha k (by positivity) (hk.le.trans hE)
  have hw := (hband _ hy _ (price (show 0 ≤ C+1 by positivity) hl hN.le).1).2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower (C+1) N) (Real.sqrt N) ≤
      (2*(C+1)+12) * Real.log (Real.log N) := by linarith
  have htail' := (htail m hm hle).trans
    (le_mul_of_one_le_right (div_nonneg hb (Nat.cast_nonneg _)) hge)
  refine h₃.trans ((add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hweight (by positivity)) (Nat.cast_nonneg _)) htail').trans_eq ?_)
  unfold B base coeff
  field_simp

end
end OffsetEnergy
