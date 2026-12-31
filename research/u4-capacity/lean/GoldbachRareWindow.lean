import GoldbachRareCover

/-!
# The average Euler factor on a short interval, uniformly in the starting point
-/

namespace RareWindow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies PrimeBand FactorLoss TruncatedProducts ClassParameters

def term (p : ℕ) := log p / (p:ℝ)^2

theorem positive (p : ℕ) : 0 ≤ term p :=
  div_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem series : Summable term := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_nat_rpow_inv.mpr (show (1:ℝ) < 3/2 by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [RareCut.slow 1 1,eventually_ge_atTop 1] with d h hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [one_mul,pow_one] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (positive _),term]
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow,div_eq_iff (by positivity),inv_mul_eq_div,eq_div_iff (by positivity),
    ← Real.rpow_add hp]
  norm_num

theorem count {Y : Finset ℕ} {a H p : ℕ} (hi : Y ⊆ Ico a (a+H)) (hp : 0 < p) :
    ((Y.filter fun y => p ∣ y).card:ℝ) ≤ (H:ℝ)/p + 1 := by
  let S := Y.filter fun y => p ∣ y
  rcases eq_empty_or_nonempty S with hh|⟨m,hm⟩
  · change (S.card:ℝ) ≤ _
    rw [hh,card_empty,Nat.cast_zero]
    positivity
  have ha := (mem_Ico.mp (hi (mem_filter.mp hm).1)).1
  refine le_trans ?_ (UniformSieve.cell_bounds (N:=H) (Nat.mod_lt (m-a) hp)).2
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => y-a)
  · intro y hy
    obtain ⟨hy,hq⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (hi hy)
    refine UniformSieve.mem_cell.mpr ⟨by change y-a < H; omega,?_⟩
    change y-a ≡ m-a [MOD p]
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl a)
    rw [Nat.sub_add_cancel h₁,Nat.sub_add_cancel ha]
    exact (Nat.modEq_zero_iff_dvd.mpr hq).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hm).2).symm
  · intro x hx y hy h
    have := (mem_Ico.mp (hi (mem_filter.mp hx).1)).1
    have := (mem_Ico.mp (hi (mem_filter.mp hy).1)).1
    change x-a = y-a at h
    omega

theorem split_at {y N : ℕ} (hy : 1 ≤ y) (hu : y ≤ N^2) (hL : 0 < log N) :
    W y.primeFactors ≤ (∑ p ∈ primes (log N), if p ∣ y then log p / p else 0) + 2 := by
  let S := y.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ log N)
  have hs : S ⊆ y.primeFactors := filter_subset _ _
  have h₁ : W S ≤ ∑ p ∈ primes (log N), if p ∣ y then log p / p else 0 := by
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    intro p hp
    obtain ⟨hm,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_primes hL.le).mpr ⟨hl,Nat.prime_of_mem_primeFactors hm⟩,
      (Nat.mem_primeFactors.mp hm).2.1⟩
  have hv := good.factors y
  have hlog : ∑ p ∈ y.primeFactors, log p ≤ 2 * log N := by
    rw [← log_value hv]
    have ht := (Nat.le_of_dvd hy (Nat.prod_primeFactors_dvd y)).trans hu
    have hh := Real.log_le_log (Nat.cast_pos.mpr hv.pos) (Nat.cast_le.mpr ht)
    simpa using hh
  have h₂ : W (y.primeFactors \ S) ≤ 2 := by
    calc
      _ ≤ ∑ p ∈ y.primeFactors \ S, log p / log N := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hm,hp'⟩ := mem_sdiff.mp hp
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hL
          (le_of_not_ge fun h => hp' (mem_filter.mpr ⟨hm,h⟩))
      _ ≤ _ := by
        rw [← Finset.sum_div,div_le_iff₀ hL]
        exact (sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun p _ _ => Real.log_natCast_nonneg p)).trans hlog
  have hid : W (y.primeFactors \ S) + W S = W y.primeFactors := sum_sdiff hs
  linarith

def mass := ∑' p, term p

theorem nonneg : 0 ≤ mass := tsum_nonneg positive

theorem columns {a H : ℕ} {Y : Finset ℕ} (hi : Y ⊆ Ico a (a+H)) {L : ℝ} (hl : 0 < L) :
    (∑ y ∈ Y, ∑ p ∈ primes L, if p ∣ y then log p / p else 0) ≤ H * mass + W (primes L) := by
  rw [sum_comm]
  have ht := mul_le_mul_of_nonneg_left (series.sum_le_tsum (primes L) (fun p _ => positive p))
    (Nat.cast_nonneg (α:=ℝ) H)
  refine le_trans ?_ (add_le_add ht (le_refl (W (primes L))))
  rw [W,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp' := ((mem_primes hl.le).mp hp).2.pos
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hv := mul_le_mul_of_nonneg_right (count hi hp')
    (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg (α:=ℝ) p))
  refine hv.trans_eq ?_
  have : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'
  rw [term]
  field_simp

theorem interval :
    ∀ᶠ N : ℕ in atTop, ∀ a H : ℕ, ∀ Y ⊆ Ico a (a+H), Y ⊆ Icc 1 (N^2) →
      ∑ y ∈ Y, P y ≤ (24+8*mass)*H + 24*log (log N) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually logsum_le,BalanceLevels.eventually_ready] with N h hn
  intro a H Y hi hy
  have hl := zero_lt_one.trans_le hn.hl
  have hh (y : ℕ) (he : y ∈ Y) : P y ≤ 24 +
      8 * (∑ p ∈ primes (log N), if p ∣ y then log p / p else 0) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hy he)
    unfold P
    linarith only [LogWindow.euler (good.factors y),split_at h₁ h₂ hl]
  have hu := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
  have hc : (Y.card:ℝ) ≤ H := Nat.cast_le.mpr ((card_le_card hi).trans_eq (by simp))
  change W (primes (log N)) ≤ 3 * log (log N) at h
  linarith only [hu,hc,columns hi hl,h]

end
end RareWindow
