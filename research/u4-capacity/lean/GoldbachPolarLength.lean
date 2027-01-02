import GoldbachPolarNormalize

/-!
# List size, approximation rate and available margin
-/

namespace PolarLength
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix

def lengthAt (k N : ℕ) := ⌈(N:ℝ) / log N ^ (2*k)⌉₊
def rate (k N : ℕ) := log N ^ (k+1) / sqrt N
def larger (C : ℝ) (k : ℕ) := C + (↑(k+1 : ℕ):ℝ) + 1

variable {C : ℝ} {k N : ℕ}

theorem size (hn : 0 < N) (hl : 1 ≤ log N) (k : ℕ) :
    0 < lengthAt k N ∧ log N ≤ rate k N ^ 2 * lengthAt k N := by
  have hp := zero_lt_one.trans_le hl
  constructor
  · exact Nat.ceil_pos.mpr (by positivity)
  calc
    log N ≤ log N^2 := by nlinarith
    _ = rate k N ^ 2 * ((N:ℝ)/log N^(2*k)) := by
      rw [rate,div_pow,sq_sqrt (Nat.cast_nonneg _),pow_succ (log N) k,mul_pow,
        mul_comm 2 k,pow_mul (log N) k 2]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _)

theorem charge (hn : 0 < N) (k : ℕ) :
    (N:ℝ)*rate k N = tolerance (↑(k+1 : ℕ)) N := by
  rw [tolerance,rpow_natCast,rate,← mul_div_assoc,div_eq_iff (by positivity)]
  rw [mul_right_comm (sqrt N),mul_self_sqrt (Nat.cast_nonneg _)]

theorem margin (hc : 0 ≤ C) (hn : 0 < N) (hl : 32 ≤ log N) (k : ℕ) :
    tolerance C N + 14*N*rate k N ≤ tolerance (larger C k) N / 2 := by
  have h₀ : 1 ≤ log N := by linarith
  have hp := zero_lt_one.trans_le h₀
  have hm (s t : ℝ) (hs : s ≤ t) : tolerance s N ≤ tolerance t N :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₀ hs) (sqrt_nonneg _)
  let r := (↑(k+1:ℕ):ℝ)
  have hv : 0 ≤ tolerance (C+r) N := by unfold tolerance;positivity
  have he : tolerance (larger C k) N = tolerance (C+r) N * log N := by
    unfold tolerance larger r
    rw [Real.rpow_add_one hp.ne',mul_assoc]
  rw [he,mul_assoc 14,charge hn]
  change tolerance C N + 14 * tolerance r N ≤ _
  linarith only [hm C (C+r) (le_add_of_nonneg_right (by unfold r;positivity)),
    hm r (C+r) (le_add_of_nonneg_left hc),mul_le_mul_of_nonneg_left hl hv,hv]

theorem eventual (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ 1 ≤ log N ∧ 0 < lengthAt k N ∧
      0 < rate k N ∧ 2*rate k N ≤ 1 ∧ log N ≤ rate k N ^ 2 * lengthAt k N ∧
      tolerance C N + 14*N*rate k N ≤ tolerance (larger C k) N / 2 := by
  filter_upwards [RareCut.slow (k+1) 2,eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 32)] with N hs hn hl
  change 32 ≤ log N at hl
  have hy : 0 < N := by omega
  have ht : 1 ≤ log N := by linarith
  have hp := zero_lt_one.trans_le ht
  obtain ⟨hm,hq⟩ := size hy ht k
  refine ⟨hn,ht,hm,by unfold rate;positivity,?_,hq,margin hc hy hl k⟩
  rw [rate,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  exact hs

end
end PolarLength
