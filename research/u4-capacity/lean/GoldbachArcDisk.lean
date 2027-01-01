import GoldbachArcMatrix

/-!
# Energy in a disk centered on the unit circle
-/

namespace ArcDisk
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcGram ArcKernel OrbitSquare
open OrbitOdd (oddSet)

variable {q : ℕ} [NeZero q]

def mass (D A : Finset ℕ) (χ : DirichletCharacter ℂ q) := 2*‖test χ A - test χ D‖^2

def disk (q : ℕ) [NeZero q] (z : ℂ) (δ : ℝ) :=
  (oddSet q).filter fun χ => ‖χ (2:ZMod q)-z‖ ≤ δ

def localEnergy (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (δ : ℝ) :=
  ∑ χ ∈ disk q z δ, mass D A χ

omit [NeZero q] in
theorem nonneg (D A : Finset ℕ) (χ : DirichletCharacter ℂ q) :
    0 ≤ mass D A χ := by unfold mass;positivity

theorem capture (ho : Odd q) (D A : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {δ : ℝ} {H : ℕ} (hH : ∀ j ∈ range H, (j:ℝ)*δ ≤ 1/2) :
    (H:ℝ)^2 * localEnergy q D A z δ ≤ 4 * total q D A z H := by
  rw [localEnergy,mul_sum,total,mul_sum]
  have hh : disk q z δ ⊆ oddSet q := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun χ => 4*(‖kernel H (tag χ z)‖^2 * (2*‖test χ A-test χ D‖^2)))
    hh (fun _ _ _ => by positivity))
  refine sum_le_sum fun χ hχ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (amplify (norm_tag ho χ hz) ?_) (nonneg _ _ _)
  intro j hj
  rw [distance χ hz]
  exact (mul_le_mul_of_nonneg_left (mem_filter.mp hχ).2 (Nat.cast_nonneg _)).trans (hH j hj)

theorem bound {u : ℂ} (hu : ‖u‖ = 1) (H : ℕ) :
    ‖kernel H u‖ ≤ H := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_pow,hu]

theorem decay {u : ℂ} (hu : ‖u‖ = 1) (H : ℕ) :
    ‖kernel H u‖ * ‖u-1‖ ≤ 2 := by
  rw [← norm_mul,kernel,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,hu,one_pow,norm_one]
  norm_num

theorem outside {u : ℂ} (hu : ‖u‖ = 1) {H : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hh : 8 ≤ H * δ^2) (ha : δ ≤ ‖u-1‖) :
    ‖kernel H u‖^2 ≤ H/2 := by
  have hp := (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (decay hu H)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
  linarith only [hh,pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hd.le) hp 2]

theorem reverse (ho : Odd q) (D A : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {δ : ℝ} {H : ℕ} (hd : 0 < δ) (hh : 8 ≤ H * δ^2) :
    total q D A z H ≤ (H:ℝ)^2 * localEnergy q D A z δ + H/2 * unweighted q D A := by
  have hu : unweighted q D A = ∑ χ ∈ oddSet q, mass D A χ := by
    rw [unweighted,mul_sum];rfl
  rw [total,hu,localEnergy,disk,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun χ hχ => ?_
  have hp := norm_tag ho χ hz
  by_cases he : ‖χ (2:ZMod q)-z‖ ≤ δ
  · rw [ite_eq_left he]
    have hv := pow_le_pow_left₀ (norm_nonneg _) (bound hp H) 2
    refine (mul_le_mul_of_nonneg_right hv (nonneg D A χ)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (nonneg _ _ _))
  rw [ite_eq_right he,mul_zero,zero_add]
  have ha : δ ≤ ‖tag χ z - 1‖ := by rw [distance χ hz]; exact (lt_of_not_ge he).le
  exact mul_le_mul_of_nonneg_right (outside hp hd hh ha) (nonneg D A χ)

end
end ArcDisk
