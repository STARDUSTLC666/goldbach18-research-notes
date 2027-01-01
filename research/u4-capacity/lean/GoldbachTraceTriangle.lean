import GoldbachTraceDiagonal
import GoldbachTraceTail

/-!
# The unsigned moment exceeds every fixed multiple of N squared
-/

namespace TraceTriangle
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceDiagonal TraceReflection TraceMangoldt TraceConductors TraceTail EulerBounds

theorem phi_product {m : ℕ} (hm : 1 ≤ m) :
    E m.primeFactors * (m.totient:ℝ) = m := by
  have he : (m.totient:ℝ) * ∏ p ∈ m.primeFactors, (p:ℝ) =
      m * ∏ p ∈ m.primeFactors, ((p:ℝ) - 1) := by
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.totient_mul_prod_primeFactors m)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod] at h
    refine h.trans ?_
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  have hpos : 0 < ∏ p ∈ m.primeFactors, ((p:ℝ) - 1) := by
    refine prod_pos (fun p hp => sub_pos.mpr ?_)
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have ht := Nat.totient_pos.mpr hm
  unfold E factor
  rw [prod_div_distrib]
  field_simp
  linarith only [he]

theorem growth {K : ℝ} (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, K*(N:ℝ)^2 < N.totient * diagonal N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : Tendsto (fun N : ℕ => (288*K) * log (log N) / log N) atTop (𝓝 0) := by
    simpa [Function.comp_def,mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hg).const_mul (288*K)
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),FactorLoss.upper,
    TraceDiagonal.lower,eventually_gt_atTop 1] with N h hE hd hn
  have hp : 0 < (N:ℝ) := by positivity
  have ht : 0 < (N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn.le)
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have h₁ := mul_le_mul_of_nonneg_right hE ht.le
  rw [phi_product hn.le] at h₁
  have h₂ := (div_lt_iff₀ hl).mp h
  have h₃ : 8*K*N < (N.totient:ℝ)*log N := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hk.le,mul_lt_mul_of_pos_left h₂ ht]
  linarith only [mul_lt_mul_of_pos_right h₃ hp,mul_le_mul_of_nonneg_left hd ht.le]

theorem total {K : ℝ} (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      K*(N:ℝ)^2 < ∑ χ ∈ other N, |score χ| := by
  filter_upwards [growth (show 0 < K+4 by positivity),TraceDiagonal.size,eventually_gt_atTop 1]
    with N h hs hn
  intro hz
  have hu := TraceParseval.unsigned (N:=N) (fun n => Λ n)
  rw [TraceMangoldt.principal] at hu
  have he (χ : DirichletCharacter ℂ N) :
      |score χ| = ‖coeff χ (fun n => Λ n)‖^2 := by rw [size_eq hn,transform hn]
  simp_rw [he]
  have hm : 0 ≤ TraceMangoldt.main N := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  unfold diagonal at h
  linarith only [h,hu,pow_le_pow_left₀ hm hs.2 2]

theorem low_mass {N : ℕ} [NeZero N] (hn : 1 < N) (hr : regular N) :
    (∑ χ ∈ low N, |score χ|) ≤ (N:ℝ)^2 / (log N)^2 := by
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  refine (sum_le_sum (g:=fun _ => ceiling N ^ 2)
    (fun χ hχ => (size_eq hn χ).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hr χ hχ) 2))).trans ?_
  rw [sum_const,nsmul_eq_mul,square,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (TraceConductors.size N) (Nat.cast_nonneg (α:=ℝ) N)]

theorem no_triangle {K : ℝ} (hk : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), regular N →
      K*(N:ℝ)^2 < ∑ χ ∈ high N, |score χ| := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [total (show 0 < K+1 by positivity),hg.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with N h hl hn
  intro hz hr
  have he : (∑ χ ∈ high N, |score χ|) + ∑ χ ∈ low N, |score χ| = ∑ χ ∈ other N, |score χ| :=
    sum_sdiff (show low N ⊆ other N from filter_subset _ _)
  have hw := (low_mass hn hr).trans (div_le_self (sq_nonneg _)
    (one_le_pow₀ (show 1 ≤ log N from hl)))
  linarith only [h hz,he,hw]

end
end TraceTriangle
