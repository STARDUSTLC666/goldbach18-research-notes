import GoldbachProductProfile

/-!
# Two prime ranges and the available logarithmic budget
-/

namespace ProductLevels
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidScale PrimeFamilies ProductWeights ProductProfile EulerBounds FactorLoss
  ExplicitCertificates
open MarkedUniform (levelZ)

theorem floor_log {x : ℝ} (hx : 2 ≤ x) :
    1 < ⌊exp x⌋₊ ∧ 1 ≤ log ⌊exp x⌋₊ ∧ x/2 ≤ log ⌊exp x⌋₊ ∧ log ⌊exp x⌋₊ ≤ x := by
  have he : 2 ≤ exp x := by linarith only [hx,Real.add_one_le_exp x]
  have hh := PrimeBand.log_floor he
  rw [log_exp] at hh
  exact ⟨Nat.le_floor (by push_cast; exact he : ((2:ℕ):ℝ) ≤ exp x),
    by linarith,by linarith,hh.2⟩

theorem size {N : ℕ} (hll : 1 ≤ log (log N)) (hL : 2048 * log (log N) ≤ log N) :
    1 < cutoff N ∧ 1 ≤ log (cutoff N) ∧ log N / 1024 ≤ log (cutoff N) ∧
      log N / (128 * log (log N)) ≤ E (primes N) ∧
      W (primes N) ≤ 3*(log N/(64*log (log N))) := by
  have hh := zero_lt_one.trans_le hll
  have h₁ := floor_log (show 2 ≤ log N / 512 by linarith)
  have h₂ := floor_log (show 2 ≤ log N / (64 * log (log N)) by
    rw [le_div_iff₀ (by positivity)]; linarith)
  let y := ⌊width N⌋₊
  change 1 < y ∧ 1 ≤ log y ∧ _ ≤ log y ∧ log y ≤ _ at h₂
  refine ⟨h₁.1,h₁.2.1,?_,?_,?_⟩
  · unfold cutoff
    linarith only [h₁.2.2.1]
  · have h₃ : log N / (128 * log (log N)) = log N / (64 * log (log N)) / 2 := by ring
    rw [h₃]
    exact h₂.2.2.1.trans (EulerBounds.lower h₂.1.le)
  have hs : good (primes N) := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hc : (primes N).card ≤ y := by
    have hi : primes N ⊆ Icc 1 y := fun p hp => mem_Icc.mpr
      ⟨(hs p hp).pos,(Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card hi
  linarith only [PeelPrice.weighted hs h₂.1.le hc,h₂.2.1,h₂.2.2.2]

theorem cost {N k : ℕ} {B : Finset ℕ} {R : AvoidRows.Table}
    (hll : 1 ≤ log (log N)) (hL : 2048 * log (log N) ≤ log N)
    (hi : primes N ⊆ BranchTable.primes N) (hb : B ⊆ primes N)
    (hr : distinct B R k) (hk : 10*(k:ℝ) ≤ log (log N)) :
    2 * load (BranchTable.primes N) (blocked B R) ≤ log (levelZ N) := by
  obtain ⟨ht,h₁,h₂,_,hy⟩ := size hll hL
  have h₃ : (BranchTable.primes N).card ≤ cutoff N := by
    have hx : BranchTable.primes N ⊆ Icc 1 (cutoff N) := fun _ hp =>
      mem_Icc.mpr ⟨(BranchTable.prime hp).pos,(Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card hx
  have h₄ := PeelPrice.weighted (B:=BranchTable.primes N) (fun _ hp => BranchTable.prime hp) ht.le h₃
  have h₅ : W B ≤ W (primes N) := sum_le_sum_of_subset_of_nonneg hb (fun p _ _ =>
    div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
  have hh := zero_lt_one.trans_le hll
  have hl : 0 < log N := by linarith
  have h₆ : k * W B ≤ 5 * log (cutoff N) := by
    refine (mul_le_mul_of_nonneg_left (h₅.trans hy) (Nat.cast_nonneg k)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 5))
    field_simp
    linarith only [hk,hh]
  rw [expense (hb.trans hi) hr,levelZ,Nat.cast_pow,log_pow]
  push_cast
  linarith only [h₄,h₆,h₁]

end
end ProductLevels
