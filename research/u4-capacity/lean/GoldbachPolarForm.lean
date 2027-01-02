import GoldbachPolarSpace

/-!
# Writing a real separator as a constant and a complex character polynomial
-/

namespace PolarForm
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace

variable {N : ℕ}

def basis (i : Coord N) (z : ℂ) : Space N := (0,fun j => if j=i then z else 0)
def atom (N : ℕ) : Space N := (1,0)

def coef (f : StrongDual ℝ (Space N)) (i : Coord N) : ℂ :=
  (f (basis i 1) : ℂ) + (f (basis i Complex.I) : ℂ) * Complex.I

def form (a : ℝ) (w : Values N) (x : Space N) : ℝ :=
  a * x.1 + ∑ i : Coord N, (conj (w i) * x.2 i).re

def price (w : Values N) := ∑ i : Coord N, ‖w i‖

def poly (a : ℝ) (w : Values N) (k : ℕ) := form a w (mark N k)

theorem components (x : Space N) :
    x = x.1 • atom N + ∑ i : Coord N, basis i (x.2 i) := by
  ext j <;> simp [atom,basis,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply]

theorem planar (f : StrongDual ℝ (Space N)) (i : Coord N) (z : ℂ) :
    f (basis i z) = (conj (coef f i)*z).re := by
  have he : basis i z = z.re • basis i 1 + z.im • basis i Complex.I := by
    apply Prod.ext
    · simp [basis]
    funext j
    by_cases h : j=i
    · simp [basis,h,Complex.real_smul]
    simp [basis,h]
  rw [he,map_add,map_smul,map_smul]
  simp [coef,Complex.mul_re]
  ring

theorem represent (f : StrongDual ℝ (Space N)) (x : Space N) :
    f x = form (f (atom N)) (coef f) x := by
  conv_lhs => rw [components x,map_add,map_smul,map_sum]
  simp only [form,smul_eq_mul,planar,mul_comm (x.1)]

theorem on_set (f : StrongDual ℝ (Space N)) (A : Finset ℕ) :
    f (dataVec N A) = ∑ i ∈ A, poly (f (atom N)) (coef f) i := by
  rw [dataVec,map_sum]
  exact sum_congr rfl fun i _ => represent f _

theorem eval_set (a : ℝ) (w : Values N) (A : Finset ℕ) :
    ∑ k ∈ A, poly a w k = a*A.card + ∑ i : Coord N, (conj (w i) * total A i.val).re := by
  simp only [poly,form,mark,mul_one,sum_add_distrib,sum_const,nsmul_eq_mul,total,
    mul_sum,Complex.re_sum]
  rw [sum_comm,mul_comm a]

theorem eval_relaxed (a : ℝ) (w : Values N) (U : Finset ℕ) (x : ℕ → ℝ) :
    testSum U x (poly a w) =
      a*weight U x + ∑ i : Coord N, (conj (w i) * dot U x i.val).re := by
  simp only [testSum,poly,form,mark,mul_one,mul_add,sum_add_distrib,
    weight,dot,mul_sum,Complex.re_sum]
  rw [sum_comm (s:=U) (t:=univ)]
  congr 1
  · exact sum_congr rfl fun i _ => mul_comm _ _
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul]
  ring_nf

end
end PolarForm
