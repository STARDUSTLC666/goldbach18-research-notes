import GoldbachBalanceShort

/-!
# Combining the degree, number of summands and period into a single cutoff
-/

namespace BalanceLevels
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitMean DeficitBudget DeficitDensity PrimeFamilies ExplicitCertificates

def depth (N : ℕ) := 2 * ⌊4 * log (log N)⌋₊
def sieveLevel (N : ℕ) := cutoff N ^ 8

structure Ready (N : ℕ) : Prop where
  hn : 1 ≤ N
  hl : 1 ≤ log N
  hll : 1 ≤ log (log N)
  hL : 2048 * log (log N) ≤ log N

theorem eventually_ready : ∀ᶠ N : ℕ in atTop, Ready N := by
  filter_upwards [ProfileSquares.asymptotics] with N h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem degree {N : ℕ} (h : Ready N) :
    0 < depth N ∧ Even (depth N) ∧ 4*log (log N) ≤ depth N ∧
      (depth N:ℝ) ≤ 8*log (log N) := by
  have hl := h.hll
  have h₁ := Nat.floor_le (by linarith : 0 ≤ 4 * log (log N))
  have h₂ := Nat.lt_floor_add_one (4 * log (log N))
  have h₃ : 4*log (log N) ≤ depth N := by
    unfold depth
    push_cast
    linarith
  refine ⟨Nat.cast_pos (α:=ℝ) |>.mp (by linarith),even_two_mul _,h₃,?_⟩
  unfold depth
  push_cast
  linarith

theorem sizes {N : ℕ} (h : Ready N) :
    1 < cutoff N ∧ 1 ≤ log (cutoff N) ∧ 1 < sieveLevel N ∧ 1 ≤ top N ∧
    sieveLevel N ^ 2 * (top N) ^ depth N ≤ level N := by
  have hh := zero_lt_one.trans_le h.hll
  have ht := ProductLevels.floor_log (show 2 ≤ log N/512 by linarith [h.hL,h.hll])
  have hw := ProductLevels.floor_log (show 2 ≤ ceiling N by
    rw [ceiling,le_div_iff₀ (by positivity)]; linarith only [h.hL])
  have hy : 1 < top N := hw.1
  have hz : 1 < sieveLevel N := one_lt_pow₀ ht.1 (by decide)
  refine ⟨ht.1,ht.2.1,hz,hy.le,?_⟩
  apply Nat.le_floor
  have hp : 0 < (cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht.1)
  have hx : 0 < (top N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hy)
  have hv : log (top N) ≤ ceiling N := hw.2.2.2
  have hd := mul_le_mul (degree h).2.2.2 hv (log_natCast_nonneg _) (by positivity)
  rw [ceiling,show 8*log (log N) * (log N / (1024 * log (log N))) = log N/128 by field_simp; ring] at hd
  unfold sieveLevel
  push_cast
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow]
  push_cast
  have ht₁ : log (cutoff N) ≤ log N / 512 := ht.2.2.2
  linarith only [hd,ht₁,h.hl]

theorem inside {N m : ℕ} (h : Ready N) {p : ℕ} (hp : p ∈ small N m) : p ≤ top N :=
  Nat.le_floor ((DeficitBudget.mem h.hll).mp hp).2.2

theorem card {N : ℕ} (m : ℕ) : (usable N m).card ≤ cutoff N := by
  have hi : usable N m ⊆ Icc 1 (cutoff N) := fun _ hp =>
    mem_Icc.mpr ⟨(ClassLift.good_others _ _ _ hp).pos,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
  simpa using card_le_card hi

end
end BalanceLevels
