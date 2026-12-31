import GoldbachRareRange
import GoldbachRareEdges
import GoldbachRareMean

/-!
# Uniform tails for many reflected almost-prime neighbors
-/

namespace RareTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open BalanceLevels RareRange RareEdges DeficitRow DivisorMoments

def rate (C : ℝ) (k : ℕ) := 4 * fee k * BalanceUniform.constant C
def exceptional (C : ℝ) (N k : ℕ) (D : Finset ℕ) :=
  (range N).filter fun y =>
    (rate C k + 1) * scale N ≤ ((neighbors (band N k) D y).card:ℝ)

theorem pos {C : ℝ} (hc : 0 ≤ C) (k : ℕ) : 0 < rate C k := by
  have := BalanceUniform.positive hc
  unfold rate fee
  positivity

theorem size {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
      (U.card:ℝ) ≤ BalanceUniform.constant C * CapacityUpper.sizeScale N := by
  filter_upwards [BalanceUniform.partition hc,eventually_ready,ClassParameters.levels]
    with N hh h hv
  intro D A hs ht U hU
  have hm : permitted N 1 := ⟨le_rfl,one_le_pow₀ ((one_le_pow₀ hv.1).trans hv.2.1),
    by simpa [tau] using one_le_pow₀ (n:=22) h.hl⟩
  have hi (n : ℕ) (_ : n ∈ U) : 1 ≤ BalanceUniform.value C N A 1 U n :=
    (BalanceTune.bounds h 1 _).1
  simpa using (sum_le_sum hi).trans (hh D A hs ht U hU 1 hm)

theorem charge {C : ℝ} {N : ℕ} (_hc : 0 ≤ C) (h : Ready N) (k : ℕ)
    {U : Finset ℕ} (hu : (U.card:ℝ) ≤ BalanceUniform.constant C * CapacityUpper.sizeScale N) :
    4 * AvoidRows.density (band N k) BalanceMask.zeros * U.card ≤ rate C k * scale N := by
  have hp := zero_lt_one.trans_le h.hl
  have hh := zero_lt_one.trans_le h.hll
  have hx : 0 ≤ fee k * log (log N) / log N := by unfold fee; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (density_bound h k)
    (by norm_num : (0:ℝ) ≤ 4)) hu (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [rate,← (DeficitRate.scales h.hl h.hll).2.2]
  ring

theorem error {N : ℕ} (h : Ready N) (k : ℕ) :
    72 * (N:ℝ)^2 / bottom N k ≤ N / (log N)^k * scale N := by
  have hp := zero_lt_one.trans_le h.hl
  have ha : 72 ≤ log N := by linarith only [h.hll,h.hL]
  have hh : 72 ≤ log N * (log (log N))^2 :=
    ha.trans (le_mul_of_one_le_right hp.le (one_le_pow₀ h.hll))
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr h.hn
  rw [bottom,pow_add,scale]
  field_simp
  linarith only [hh]

theorem few {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ k : ℕ,
      ((exceptional C N k U).card:ℝ) ≤ N / (log N)^k := by
  filter_upwards [size hc,eventually_ready] with N hs h
  intro D A hd ht U hu k
  let E := exceptional C N k U
  have hi : U ⊆ range N := fun n hn => mem_range.mpr (hu.elim
    (fun e => (hd.1 n (e hn)).2) (fun e => (hd.2.1 n (e hn)).2.1))
  have he : E ⊆ range N := filter_subset _ _
  have hh := edge_bound (primes N k) (big h k) (RareRange.lower _ _)
    (periods h) (share_bound h k) hi he
  have hl : ∑ _y ∈ E, (rate C k + 1) * scale N ≤
      ∑ y ∈ E, ((neighbors (band N k) U y).card:ℝ) :=
    sum_le_sum fun _ hy => (mem_filter.mp hy).2
  rw [sum_const,nsmul_eq_mul] at hl
  have hr := mul_le_mul_of_nonneg_right (charge hc h k (hs D A hd ht _ hu))
    (Nat.cast_nonneg (α:=ℝ) E.card)
  apply le_of_mul_le_mul_right _ (BalanceScale.positive h)
  change (E.card:ℝ) * scale N ≤ _
  linarith only [hh,hl,hr,error h k]

end
end RareTail
