import GoldbachQuotaFinal

/-!
# An elementary exponential bound for a two-coordinate move
-/

namespace PolarTangent
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section


theorem tangent {l b d : ℝ} (hl : 0 < l) (hs : 16*l ≤ 1)
    (hb : |b| ≤ 3*l) (hd : |d| ≤ 1) :
    exp (d*b - 16*l^2*d^2) ≤ 1 + d*b := by
  have hp : 0 ≤ l*|d| := by positivity
  have hh : 16*(l*|d|) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hd).trans hs
  have hy : |d*b - 16*l^2*d^2| ≤ 4*l*|d| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*l^2*d^2)]
    have h : 16*(l*|d|)*(l*|d|) ≤ l*|d| := mul_le_of_le_one_left hp hh
    rw [mul_assoc,← sq,mul_pow,sq_abs] at h
    linarith only [h,mul_le_mul_of_nonneg_left hb (abs_nonneg d)]
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (hy.trans (by linarith only [hh])))).2
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs,mul_pow,sq_abs] at hsq
  linarith only [he,hsq]

theorem coeff {l s t u v : ℝ} (hl : 0 < l) (hs : 16*l ≤ 1)
    (ha : |s| ≤ 1) (hb : |t| ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    |l*(s-t)+16*l^2*(v-u)| ≤ 3*l := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (16*l^2),abs_of_pos hl,abs_of_nonneg (by positivity : 0 ≤ 16*l^2)]
  have h₁ : |s-t| ≤ 2 := (abs_sub s t).trans (by linarith)
  have h₂ : |v-u| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hl.le,
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 16*l^2),mul_le_mul_of_nonneg_right hs hl.le]

end
end PolarTangent
