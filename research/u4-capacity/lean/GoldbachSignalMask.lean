import GoldbachSignalBudget

/-!
# Uniform estimates for arbitrary real masks, including masks chosen after the swap
-/

namespace SignalMask
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection SignalProject SignalBudget
variable {N : ℕ} [NeZero N]

theorem contract (w : ℕ → ℝ) (hw : ∀ x ∈ points N, |w x| ≤ 1)
    (T : Finset (DirichletCharacter ℂ N)) :
    ∑ χ ∈ T, ‖coeff χ w‖^2 ≤ N.totient * (N:ℝ) := by
  have ht : ∑ x ∈ points N, (w x)^2 ≤ (N:ℝ) := by
    have hi : points N ⊆ range N := fun x hx => mem_range.mpr (inside hx).2.1
    have he (x : ℕ) (hx : x ∈ points N) : (w x)^2 ≤ (1:ℝ) := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hw x hx) 2
    have hv := sum_le_sum he
    rw [sum_const,nsmul_eq_mul,mul_one] at hv
    exact hv.trans (Nat.cast_le.mpr ((card_le_card hi).trans_eq (card_range _)))
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [TraceParseval.squares]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

theorem inner (D A : Finset ℕ) (χ : DirichletCharacter ℂ N) (w : ℕ → ℝ) :
    ∑ x ∈ points N, w x * sample D A x χ = (conj (coeff χ w) * wave D A χ).re := by
  unfold coeff
  rw [map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [map_mul,Complex.conj_ofReal,TraceReflection.inverse χ (inside hx).2.2,
    show χ (x:ZMod N)⁻¹ * (w x:ℂ) * wave D A χ =
      (w x:ℂ)*(χ (x:ZMod N)⁻¹ * wave D A χ) by ring,Complex.re_ofReal_mul]
  rfl

theorem weak {D A : Finset ℕ} {k : ℕ}
    (he : (∑ χ ∈ lowerSet N, ‖wave D A χ‖^2) * (log N)^(k*2) ≤ N.totient * (N:ℝ))
    (T : Finset (DirichletCharacter ℂ N)) (ht : T ⊆ lowerSet N)
    (w : ℕ → ℝ) (hw : ∀ x ∈ points N, |w x| ≤ 1) :
    |∑ x ∈ points N, w x * ∑ χ ∈ T, sample D A x χ| * (log N)^k ≤ N.totient * (N:ℝ) := by
  have h₁ := contract w hw T
  have h₂ := (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (f:=fun χ => ‖wave D A χ‖^2) ht
      (fun _ _ _ => sq_nonneg _)) (by positivity : 0 ≤ (log N)^(k*2))).trans he
  have hl := Real.log_natCast_nonneg N
  have h₃ (χ : DirichletCharacter ℂ N) :
      |(conj (coeff χ w) * wave D A χ).re| ≤ ‖coeff χ w‖ * ‖wave D A χ‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using
      Complex.abs_re_le_norm (conj (coeff χ w) * wave D A χ)
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [inner]
  refine (mul_le_mul_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=T) (fun χ _ => h₃ χ))) (pow_nonneg hl k)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul]
  refine (mul_le_mul_of_nonneg_right (sum_mul_sq_le_sq_mul_sq T
    (fun χ => ‖coeff χ w‖) (fun χ => ‖wave D A χ‖)) (by positivity)).trans ?_
  rw [mul_assoc,sq (N.totient * (N:ℝ))]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

end
end SignalMask
