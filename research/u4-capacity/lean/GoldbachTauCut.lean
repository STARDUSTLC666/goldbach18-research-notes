import GoldbachTauMoment

/-!
# An explicit divisor cutoff below the square of log N

At the endpoint s = 1 / log 2 the moment has exponent e. Its upper tail
therefore pays the full U4 scale starting at 2^(e ℓ - log ℓ).
-/

namespace TauCut
open Filter Finset Real SwapAveraging CharacterTransfer MaskCapacity PairedAsymptotic
  PrimeCount DivisorMoments
open scoped Classical
noncomputable section

def threshold (N : ℕ) := exp (cutoff N * log 2)
def large (N : ℕ) (S : Finset ℕ) := S.filter fun n => threshold N ≤ tau (N-n)

theorem log_pos : 0 < log 2 := Real.log_pos (by norm_num)

theorem threshold_power (N : ℕ) :
    threshold N ^ ((log 2)⁻¹) = exp (cutoff N) := by
  rw [threshold,Real.rpow_def_of_pos (exp_pos _),Real.log_exp,
    mul_assoc,mul_inv_cancel₀ log_pos.ne',mul_one]

theorem upper {C : ℝ} (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((large N (D ∪ A)).card:ℝ) ≤ K * scale N := by
  have hp := inv_pos.mpr log_pos
  obtain ⟨K,hK,h⟩ := TauMoment.full hc hp.le
  refine ⟨K,hK,?_⟩
  filter_upwards [h,ProfileSquares.asymptotics] with N hu hn
  intro he D A hs ht
  have hh := hu he D A hs ht
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),mul_inv_cancel₀ log_pos.ne'] at hh
  have hi : ∑ _n ∈ large N (D ∪ A), exp (cutoff N) ≤
      ∑ n ∈ D ∪ A, tau (N-n)^((log 2)⁻¹) := by
    have hsub : large N (D ∪ A) ⊆ D ∪ A := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      Real.rpow_nonneg (tau_pos _) _))
    refine sum_le_sum fun n hn' => ?_
    rw [← threshold_power]
    exact Real.rpow_le_rpow (exp_pos _).le (mem_filter.mp hn').2 hp.le
  rw [sum_const,nsmul_eq_mul] at hi
  have hell : 0 < ell N := zero_lt_one.trans_le hn.2.2.1
  apply le_of_mul_le_mul_right _ (exp_pos (cutoff N))
  refine (hi.trans hh).trans_eq ?_
  rw [cutoff,Real.exp_sub,Real.exp_log hell,← base_scale]
  change K * base N * _ = K * (ell N * base N) * _
  field_simp

theorem exponent : exp 1 * log 2 < 189/100 := by
  have h₁ : exp 1 ≤ 2719/1000 := by linarith [Real.exp_one_lt_d9]
  have h₂ : log 2 ≤ 694/1000 := by linarith [Real.log_two_lt_d9]
  exact (mul_le_mul h₁ h₂ log_pos.le (by norm_num)).trans_lt (by norm_num)

theorem shape {N : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ ell N) :
    threshold N = log N ^ (exp 1 * log 2) / ell N ^ log 2 ∧
    threshold N < log N ^ ((189:ℝ)/100) := by
  have hp := zero_lt_one.trans_le hl
  have h₀ := zero_lt_one.trans_le hll
  constructor
  · rw [threshold,cutoff,sub_mul,Real.exp_sub,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos h₀]
    unfold ell
    ring_nf
  rw [threshold,Real.rpow_def_of_pos hp,Real.exp_lt_exp,cutoff,sub_mul]
  have hh : 0 ≤ log (ell N)*log 2 := mul_nonneg (Real.log_nonneg hll) log_pos.le
  have he := mul_lt_mul_of_pos_left exponent h₀
  change _ < ell N * _
  linarith only [hh,he]

theorem count {N n : ℕ} (hn : n < N) (h : tau (N-n) < threshold N) :
    ((N-n).primeFactors.card:ℝ) < cutoff N := by
  have hx := Nat.sub_pos_of_lt hn
  have he := (WindowIncidence.divisors hx).trans_lt h
  have hh := Real.log_lt_log (by positivity) he
  rw [Real.log_pow,threshold,Real.log_exp] at hh
  exact lt_of_mul_lt_mul_right hh log_pos.le

end
end TauCut
