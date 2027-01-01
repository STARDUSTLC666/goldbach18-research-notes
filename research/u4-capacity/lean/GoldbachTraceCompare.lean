import GoldbachTraceCentral
import GoldbachTraceMany

/-!
# Two-sided comparison at the scale of the original U4 problem
-/

namespace TraceCompare
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceScale TraceMangoldt TraceTail

def gap (N : ℕ) [NeZero N] := (TraceMangoldt.main N)^2 - bulk N
def weight (N : ℕ) := N.totient * TraceScale.unit N

theorem compare_gap : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), regular N →
    let R := ((representations N).card:ℝ)
    let L := log N
    (gap N ≤ N.totient * (R * L^2 + 2 * N / L)) ∧
    (N.totient * (R * L^2) ≤ 4 * gap N + N.totient * (5 * N / L)) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [TraceCentral.lower,prime_powers,eventually_gt_atTop 1,
    hg.eventually (eventually_ge_atTop 1)] with N hc hp hn hl
  intro hz hr
  change 1 ≤ log N at hl
  have hl' := zero_lt_one.trans_le hl
  have ht := Nat.cast_nonneg (α:=ℝ) N.totient
  have hm : |gap N - N.totient * joint N| ≤ N.totient * ((N:ℝ)/log N) := by
    have he : gap N - N.totient * joint N = bias N - bulk N := by
      unfold gap bias
      linarith only [balance (N:=N)]
    rw [he,← mul_div_assoc]
    exact (small_phi hn hr).trans (div_le_div_of_nonneg_left (by positivity) hl'
      (le_self_pow₀ hl (by decide : 2 ≠ 0)))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hm
  have hw := (joint_bounds N).2.trans (RarePowers.upper N)
  dsimp only
  constructor
  · rw [mul_div_assoc]
    linarith only [h₂,mul_le_mul_of_nonneg_left hw ht,mul_le_mul_of_nonneg_left hp ht]
  rw [mul_div_assoc]
  linarith only [h₁,mul_le_mul_of_nonneg_left hc ht]

theorem transfer : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), regular N → ∀ B : ℝ,
    (((representations N).card:ℝ) ≤ B * scale N → gap N ≤ (B+2) * weight N) ∧
    (gap N ≤ B * weight N → ((representations N).card:ℝ) ≤ (4*B+5) * scale N) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [compare_gap,hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with N h hl he
  intro hz hr B
  change 1 ≤ log N at hl
  have hp := zero_lt_one.trans_le hl
  have ht : 0 < (N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have hu := mul_le_mul_of_nonneg_left (TraceScale.lower (N:=N) hl he).1 ht.le
  obtain ⟨h₁,h₂⟩ := h hz hr
  rw [mul_div_assoc] at h₁ h₂
  unfold weight
  constructor
  · intro hb
    have hx := mul_le_mul_of_nonneg_right hb (sq_nonneg (log N))
    rw [mul_assoc,rescale hp] at hx
    linarith only [h₁,hu,mul_le_mul_of_nonneg_left hx ht.le]
  intro hb
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [mul_assoc,rescale hp]
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₂,hu,hb]

end
end TraceCompare
