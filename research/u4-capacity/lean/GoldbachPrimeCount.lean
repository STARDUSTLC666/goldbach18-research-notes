import GoldbachFullMoment

/-!
# Uniform upper deviations for the number of distinct prime factors

For each fixed T at least one, this estimate holds simultaneously for every
tilt t in [1,T] and every real threshold. No cutoff on the prime is imposed.
-/

namespace PrimeCount
open Finset Filter Real SwapAveraging CharacterTransfer MaskCapacity PairedAsymptotic
  EulerBounds PrimeFamilies PrimeWeights CleanRows
open scoped Classical
noncomputable section

def ell (N : ℕ) := log (log N)
def many (N : ℕ) (S : Finset ℕ) (r : ℝ) :=
  S.filter fun n => r ≤ ((N-n).primeFactors.card:ℝ)

theorem harmonic :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ N.primesLE, ((p:ℝ)-1)⁻¹) ≤ ell N + (log 32 + 1) := by
  filter_upwards [SingleDivisor.product_bound,ProfileSquares.asymptotics] with N h hn
  have hg : good N.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hl := zero_lt_one.trans_le hn.2.1
  have hc := Real.log_le_log (zero_lt_one.trans_le (E_ge hg)) h
  rw [Real.log_mul (by norm_num) hl.ne',E,Real.log_prod
    (fun p hp => (zero_lt_one.trans_le (factor_ge (hg p hp))).ne')] at hc
  have point (p : ℕ) (hp : p ∈ N.primesLE) :
      ((p:ℝ)-1)⁻¹ ≤ log (factor p) + correction p := by
    have hp' : 1 < (p:ℝ) := by exact_mod_cast (hg _ hp).one_lt
    have hh := Real.one_sub_inv_le_log_of_pos (zero_lt_one.trans_le (factor_ge (hg _ hp)))
    have h₁ : 1 - (factor p)⁻¹ = (p:ℝ)⁻¹ := by
      unfold factor
      field_simp
      ring
    rw [h₁] at hh
    unfold correction
    linarith only [hh]
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib]
  unfold ell
  linarith only [hc,corr_bound hg]

theorem mgf {C T : ℝ} (hc : 0 ≤ C) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → ∀ t : ℝ, 1 ≤ t → t ≤ T →
      ∑ n ∈ D ∪ A, exp ((N-n).primeFactors.card * log t) ≤
        K * base N * exp (t * ell N) := by
  obtain ⟨K,hK,h⟩ := SwapMoment.full hc (Real.log_nonneg hT)
  let R := (T-1)*(log 32+1)
  refine ⟨K * exp R,by positivity,?_⟩
  filter_upwards [h,harmonic,ProfileSquares.asymptotics] with N hu hh hn
  intro he D A hs ht t h₁ h₂
  have hp := zero_lt_one.trans_le h₁
  have hL := zero_lt_one.trans_le hn.2.1
  have hv := SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1
  have hb : PrimeTilt.bounded N (log T) (fun _ => log t) := fun _ _ =>
    ⟨Real.log_nonneg h₁,Real.log_le_log hp h₂⟩
  have hm : PrimeTilt.mean N (fun _ => log t) ≤ (t-1)*ell N + R := by
    simp only [PrimeTilt.mean,Real.exp_log hp,div_eq_mul_inv,← mul_sum]
    refine (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h₁)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub h₂ (le_refl (1:ℝ)))
      (by have := Real.log_nonneg (show (1:ℝ) ≤ 32 by norm_num); positivity))
  have hh' := hu he D A hs ht _ hb
  simp only [PrimeTilt.size,sum_const,nsmul_eq_mul] at hh'
  refine hh'.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm)
    (by positivity : 0 ≤ K * volume N)).trans_eq ?_)
  have hel : exp (ell N) = log N := Real.exp_log hL
  rw [volume,← hel,show (t-1)*ell N+R = t*ell N-ell N+R by ring,
    Real.exp_add,Real.exp_sub]
  field_simp

theorem upper {C T : ℝ} (hc : 0 ≤ C) (hT : 1 ≤ T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → ∀ t : ℝ, 1 ≤ t → t ≤ T →
      ∀ r : ℝ, ((many N (D ∪ A) r).card:ℝ) ≤ K * base N * exp (t * ell N - r * log t) := by
  obtain ⟨K,hK,h⟩ := mgf hc hT
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hu
  intro he D A hs ht t h₁ h₂ r
  have h₃ : ∑ _n ∈ many N (D ∪ A) r, exp (r*log t) ≤
      ∑ n ∈ D ∪ A, exp ((N-n).primeFactors.card * log t) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show many N (D ∪ A) r ⊆ D ∪ A from filter_subset _ _) (fun _ _ _ => (exp_pos _).le))
    exact sum_le_sum fun n hn => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mem_filter.mp hn).2 (Real.log_nonneg h₁))
  rw [sum_const,nsmul_eq_mul] at h₃
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact h₃.trans (hu he D A hs ht t h₁ h₂)

def cutoff (N : ℕ) := exp 1 * ell N - log (ell N)

theorem endpoint {C : ℝ} (hc : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((many N (D ∪ A) (cutoff N)).card:ℝ) ≤ K * scale N ∧
      ((many N (D ∪ A) (exp 1 * ell N)).card:ℝ) ≤ K * base N := by
  have ht : 1 ≤ exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  obtain ⟨K,hK,h⟩ := upper hc ht
  refine ⟨K,hK,?_⟩
  filter_upwards [h,ProfileSquares.asymptotics] with N hu hn
  intro he D A hs htests
  have hr := hu he D A hs htests _ ht le_rfl
  have hp : 0 < ell N := zero_lt_one.trans_le hn.2.2.1
  constructor
  · refine (hr (cutoff N)).trans_eq ?_
    rw [Real.log_exp,mul_one,cutoff,sub_sub_cancel,Real.exp_log hp,← base_scale,ell]
    ring
  simpa only [Real.log_exp,mul_one,sub_self,Real.exp_zero] using hr (exp 1 * ell N)

end
end PrimeCount
