import GoldbachBeaconWeights

/-!
# Mean estimates for two different sieve levels
-/

namespace BeaconMass
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open SieveFamily SieveMass EulerBounds FactorLoss BeaconWeights ExplicitCertificates

def ready (x : ℕ) := 1 < x ∧ 1 ≤ log x ∧ W x.primesLE ≤ 3*log x ∧
    W (x^16).primesLE ≤ 3*log ((x^16:ℕ):ℝ)

theorem eventual : ∀ᶠ x : ℕ in atTop, ready x := by
  have hg := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hw : ∀ᶠ n : ℕ in atTop, W n.primesLE ≤ 3*log n := by
    filter_upwards [hg.eventually logsum_le] with n hn
    simpa only [PrimeBand.primes,Nat.floor_natCast] using hn
  obtain ⟨m,hm⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_gt_atTop 1,(Real.tendsto_log_atTop.comp hg).eventually
    (eventually_ge_atTop 1),eventually_ge_atTop m] with x hx hl hn
  exact ⟨hx,hl,hm _ hn,hm _ (hn.trans (le_self_pow₀ hx.le (by decide)))⟩

theorem root {t : ℕ} (ht : ready t) : log t ≤ 2 * total 0 (t^16) := by
  have hp : 0 < E t.primesLE := lt_of_lt_of_le zero_lt_one
    (one_le_prod₀ (fun p h => factor_ge (good_primes _ _ h)))
  have hh := FreeTarget.compare_local (t:=t) (Even.zero (α:=ℕ))
  rw [filter_true_of_mem (fun _ _ => dvd_zero _)] at hh
  rw [sq] at hh
  exact (EulerBounds.lower ht.1.le).trans ((le_of_mul_le_mul_right hh hp).trans
    (truncated Even.zero ht.1 ht.2.2.1))

theorem large : ∀ᶠ N : ℕ in atTop,
    1 < cutoff N ∧ log N ≤ 2048 * total 0 ((cutoff N)^16) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => Real.exp (Real.log N / 512)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ) < 512))
  have ht : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp hx
  filter_upwards [ht.eventually eventual,hl.eventually (eventually_ge_atTop 1024),
    hx.eventually (eventually_ge_atTop 2)] with N h hL hX
  have hu := (PrimeBand.log_floor hX).1
  rw [Real.log_exp] at hu
  change 1024 ≤ log N at hL
  change log N / 512 - 1 ≤ log (cutoff N) at hu
  exact ⟨h.1,by linarith only [hu,hL,root h]⟩

theorem combined {N x Z : ℕ} (hn : 1 ≤ N) (he : Even N) (hl : 0 < log N)
    (hx : ready x) (hZ : 1 ≤ Z) (ht : log N ≤ 2048 * total 0 Z) :
    1 / total N (x^16) * (1 / total 0 Z * E (x^16).primesLE) ≤
      2097152 * E N.primeFactors / (log N * log x) := by
  have h₁ := (pow_le_pow_left₀ (Real.log_natCast_nonneg x)
    (EulerBounds.lower hx.1.le) 2).trans (compare_prod he hn)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (truncated he hx.1 hx.2.2.1)
    (zero_le_one.trans (UniformPairs.factor_one N)))
  have h₃ := LogWindow.euler (good_primes (x^16))
  have hw := hx.2.2.2
  rw [Nat.cast_pow,Real.log_pow] at hw
  norm_num at hw
  have h₄ : E (x^16).primesLE ≤ 512 * log x := by linarith only [hw,h₃,hx.2.1]
  have h₅ := mul_le_mul_of_nonneg_right h₂ hl.le
  have h₆ := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (show 0 ≤ 2*total N (x^16) from
      mul_nonneg (by norm_num) (total_pos he (one_le_pow₀ hx.1.le)).le)
      (zero_le_one.trans (UniformPairs.factor_one N)))
  have hp := total_pos he (one_le_pow₀ hx.1.le (n:=16))
  have hq := total_pos (Even.zero (α:=ℕ)) hZ
  have hy := zero_lt_one.trans_le hx.2.1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
    (by positivity : 0 ≤ 1/total 0 Z)) (by positivity : 0 ≤ 1/total N (x^16))).trans ?_
  field_simp
  linarith only [h₅,h₆]

end
end BeaconMass
