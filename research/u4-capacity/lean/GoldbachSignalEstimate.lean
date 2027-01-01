import GoldbachSignalPrime

/-!
# The mixed moment for the full prime list estimates the swap size at U4 precision
-/

namespace SignalEstimate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open SignalProject SignalCross SignalPrime SignalDecode Restorable

def correlation (N : ℕ) [NeZero N] (D A : Finset ℕ) (b : Bool) :=
  mixed N b D A (original N) / (N.totient:ℝ)

theorem display {N : ℕ} [NeZero N] (D A : Finset ℕ) (b : Bool) :
    mixed N b D A (original N) = mixed N b D A (SignalPrime.primes N) := by
  unfold mixed
  simp_rw [SignalPrime.restricted]

theorem unit_bound : ∀ᶠ N : ℕ in atTop, 0 < log N ∧ 0 ≤ scale N ∧
    (N:ℝ) ≤ scale N * (log N)^4 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with N hl he
  change 1 ≤ log N at hl
  have hp := zero_lt_one.trans_le hl
  unfold scale
  refine ⟨hp,by positivity,?_⟩
  have ha : 1 ≤ (log (log N))^2 * log N :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (show 1 ≤ log (log N) from he)) hl
  refine (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) ha).trans_eq ?_
  field_simp

theorem uniform {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : Bool, |(D.card:ℝ) - correlation N D A b| * (log N)^k ≤
        ((active N D A).card:ℝ) * (log N)^k + 3 * (N:ℝ) := by
  filter_upwards [SignalCross.arbitrary hc k,SignalReadout.small k] with N h hx
  intro hz D A hs ht b
  let V := ∑ p ∈ SignalPrime.primes N, value N b D A p
  have hp : 0 < (N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have he : |V - correlation N D A b| * (log N)^k ≤ 2 * (N:ℝ) := by
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,correlation,
      mul_div_cancel₀ _ hp.ne',display]
    unfold V
    linarith only [h hz D A hs ht b _ SignalPrime.inside_primes]
  have hl := pow_nonneg (log_natCast_nonneg N) k
  have hh := abs_sub_le (D.card:ℝ) V (correlation N D A b)
  have hw : |(D.card:ℝ) - V| ≤ 2*log N + (active N D A).card := SignalPrime.compare hs b
  linarith only [mul_le_mul_of_nonneg_right hh hl,mul_le_mul_of_nonneg_right hw hl,he,hx]

theorem close {C : ℝ} (hc : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : Bool, |(D.card:ℝ) - correlation N D A b| ≤ M * scale N := by
  obtain ⟨M,hM,hm⟩ := ExplicitCertificates.active_estimate hc
  refine ⟨M+3,by positivity,?_⟩
  filter_upwards [hm,uniform hc 4,unit_bound] with N h ht hu
  intro hz he D A hs ha b
  apply le_of_mul_le_mul_right _ (pow_pos hu.1 4)
  linarith only [ht hz D A hs ha b,hu.2.2,
    mul_le_mul_of_nonneg_right (h he D A hs ha) (pow_nonneg hu.1.le 4)]

theorem free_close {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      |((free N D A).card:ℝ) - score N D A| ≤ 3 * scale N := by
  filter_upwards [read_free hc 4,unit_bound] with N h hu
  intro hz D A hs ht
  apply le_of_mul_le_mul_right _ (pow_pos hu.1 4)
  linarith only [h hz D A hs ht,hu.2.2]

end
end SignalEstimate
