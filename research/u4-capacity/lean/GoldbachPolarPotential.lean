import GoldbachPolarStep
import GoldbachPolarTangent

/-!
# A variance penalty controls a finite family of linear tests
-/

namespace PolarPotential
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep

def term (U : Finset ℕ) (l : ℝ) (x y f : ℕ → ℝ) :=
  exp (l*(testSum U y f - testSum U x f) + 8*l^2*variance U y)

def phi (U : Finset ℕ) (F : Finset (ℕ → ℝ)) (l : ℝ) (x y : ℕ → ℝ) :=
  ∑ f ∈ F, term U l x y f

def slope (l : ℝ) (y f : ℕ → ℝ) (i j : ℕ) :=
  l*(f i - f j) + 16*l^2*(y j - y i)

def derivative (U : Finset ℕ) (F : Finset (ℕ → ℝ)) (l : ℝ) (x y : ℕ → ℝ) (i j : ℕ) :=
  ∑ f ∈ F, term U l x y f * slope l y f i j

variable {l : ℝ} {N i j : ℕ} {U : Finset ℕ} {x y : ℕ → ℝ} {F : Finset (ℕ → ℝ)}

theorem down (hl : 0 < l) (hs : 16*l ≤ 1) (hf : ∀ f ∈ F, ∀ k, |f k| ≤ 1)
    (hy : Valid N U y) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (ha : derivative U F l x y i j ≤ 0) (d : ℝ) (hd : 0 < d) (ht : d ≤ 1) :
    phi U F l x (step y i j d) ≤ phi U F l x y := by
  refine le_trans (b:=phi U F l x y + d * derivative U F l x y i j) ?_
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd.le ha))
  unfold phi derivative
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun f h => ?_
  have hb : |slope l y f i j| ≤ 3*l :=
    PolarTangent.coeff hl hs (hf f h i) (hf f h j) (hy.1 i) (hy.1 j)
  have hu := PolarTangent.tangent hl hs hb ((abs_of_pos hd).le.trans ht)
  have he : term U l x (step y i j d) f =
      term U l x y f * exp (d*slope l y f i j - 16*l^2*d^2) := by
    unfold term slope
    rw [← exp_add,PolarStep.linear hi hj hne,quadratic hi hj hne]
    congr 1
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq (by unfold term;ring)

theorem reverse (U : Finset ℕ) (F : Finset (ℕ → ℝ)) (l : ℝ)
    (x y : ℕ → ℝ) (i j : ℕ) :
    derivative U F l x y j i = -derivative U F l x y i j := by
  unfold derivative
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun f _ => ?_
  unfold slope
  ring

end
end PolarPotential
