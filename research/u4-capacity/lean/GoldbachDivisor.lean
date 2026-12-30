import GoldbachSlices

/-!
# A single prescribed divisor of the complement

Mask every prime up to N at once. The auxiliary Euler factor is then O(log N)
including the original primes of N. Dividing out an exact power of p
keeps the second variable on an invertible affine progression.
-/

namespace SingleDivisor
open Finset Filter Real PrimeFamilies SieveDiagonal MaskedTarget MaskCapacity
  EulerBounds SemiprimeReduction ClassParameters ClassBand MarkedUniform
  ProfileDivisors ProfileTransfer ClassCapacity
open scoped Classical
noncomputable section

theorem product_bound : ∀ᶠ N : ℕ in atTop, E N.primesLE ≤ 32*log N := by
  filter_upwards [ProfileSquares.asymptotics,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually FactorLoss.logsum_le] with N h hw
  change FactorLoss.W (PrimeBand.primes N) ≤ 3*log N at hw
  rw [PrimeBand.primes,Nat.floor_natCast] at hw
  have hs : good N.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  linarith only [h.2.1,LogWindow.euler hs,hw]

theorem factors {N m z M : ℕ} (hm : m ≤ N)
    (hM : Auxiliary N z (m.primeFactors ∪ N.primesLE) M) : P M = E N.primesLE := by
  have hs (a : ℕ) (h : a ≤ N) : a.primeFactors ⊆ N.primesLE :=
    fun _ hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans h,
      Nat.prime_of_mem_primeFactors hp⟩
  rw [P,hM.factors,union_eq_right.mpr (hs m hm),union_eq_right.mpr (hs _ le_rfl)]

theorem weighted_all {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ hz : 1 ≤ levelZ N, ∀ m : ℕ, 1 ≤ m → m ≤ level N →
    ∀ M : ℕ, ∀ hM : Auxiliary N (levelZ N) (m.primeFactors ∪ N.primesLE) M,
    ∀ k : PeriodicSieve.Kernel ((levelZ N)^2), k.energy = ((coeffs hM.even hz).kernel M).energy →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
    (∑ a ∈ balanced C N A, SliceKernel.weighted N m k a) ≤
      coeff C * base N * (32*log N) / m := by
  obtain ⟨K,_,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [ProfileSquares.asymptotics,eventually_gt_atTop 1,levels,range_bound hC,
    CapacityUpper.lower_wide (C+1), (CapacityUpper.lower_grows (C+1)).eventually (eventually_ge_atTop K),
    mass_uniform,ClassParameters.overhead,product_bound] with N h hn hv hr hwide hy hmass htail hprod
  intro hz m hm hle M hM k hk A ha
  have hl := h.2.1
  have hll := h.2.2.1
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl' := zero_lt_one.trans_le hl
  have hb := base_nonneg hl
  have h₁ : (m:ℝ) ≤ level N := Nat.cast_le.mpr hle
  have h₂ : ((levelZ N ^ 2:ℕ):ℝ) ≤ level N := Nat.cast_le.mpr hv.2.1
  let B := 32*Real.log N
  have hge : 1 ≤ B := by unfold B; linarith
  have hmn : m ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (h₁.trans hr.2.1).trans (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hN.le (by decide)⟩)
  have hfactor : P M ≤ B := (factors hmn hM).le.trans hprod
  have hpos := zero_lt_one.trans_le hge
  have hE : ((coeffs hM.even hz).kernel M).energy ≤ 2097152 * B / (Real.log N)^2 := by
    refine (FiniteEnergy.Diagonal.bound (diagonal hM.even hz)).trans ?_
    have hm' := SieveFamily.total_pos hM.even hz
    rw [diagonal_mass,div_le_div_iff₀ hm' (sq_pos_of_pos hl'),one_mul]
    refine (hmass.2 M (h.1.trans hM.ge) hM.even).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor (by norm_num)) hm'.le
  have h₃ := SliceRows.sum_rows hm (h₁.trans hr.1) (h₂.trans hr.1)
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

theorem exact_count {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 1 ≤ m → m ≤ level N →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
    ((group C N (levelZ N) m N.primesLE A).card:ℝ) ≤
      coeff C * base N * (32*log N) / m := by
  filter_upwards [weighted_all hC,levels,eventually_ge_atTop 1] with N h hv hn
  intro he m hm hle A ha
  let S := N.primesLE
  have hs : good S := fun _ hp => (Nat.mem_primesLE.mp hp).2
  obtain ⟨M,hM⟩ := build hn he (levelZ N) ((good.factors m).union hs)
  let U := group C N (levelZ N) m S A
  let k := (coeffs hM.even hv.1).kernel M
  have h₁ (a : ℕ) (ha' : a ∈ U) : (1:ℝ) ≤ SliceKernel.weighted N m k a :=
    (SliceKernel.majorant hM hv.1 hm _ (mem_filter.mp ha').2).symm.le
  have h₂ : U ⊆ balanced C N A := filter_subset _ _
  have h₃ := (sum_le_sum h₁).trans
    (sum_le_sum_of_subset_of_nonneg h₂ (fun _ _ _ => SliceKernel.nonneg _ _ _ _))
  rw [sum_const,nsmul_eq_mul,mul_one] at h₃
  exact h₃.trans (h hv.1 m hm hle M hM k rfl A ha)

end
end SingleDivisor
