import GoldbachArcKernel

/-!
# The difference of two frequencies is a single dyadic dilation
-/

namespace ArcGram
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcKernel ArcBudget
open OrbitOdd (oddSet)
variable {q : ℕ} [NeZero q]

def cell (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (i j : ℕ) :=
  ∑ χ ∈ oddSet q,
    (conj (tag χ z ^ i) * tag χ z ^ j).re * (2*‖test χ A - test χ D‖^2)

theorem cancel {u : ℂ} (hu : ‖u‖ = 1) {i j : ℕ} (h : i ≤ j) :
    conj (u^i)*u^j = u^(j-i) := by
  have he : conj (u^i)*u^i = 1 := ArcKernel.unit (by rw [norm_pow,hu,one_pow])
  conv_lhs => rhs;rw [← Nat.add_sub_of_le h,pow_add]
  rw [← mul_assoc,he,one_mul]

theorem symmetric (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (i j : ℕ) :
    cell q D A z i j = cell q D A z j i := by
  refine sum_congr rfl fun χ _ => ?_
  have he (a b : ℂ) : (conj a * b).re = (conj b * a).re := by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [he]

theorem identify (ho : Odd q) (D A : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {i j : ℕ} (h : i ≤ j) :
    cell q D A z i j = (conj z ^ (j-i) * corr q (2^(j-i)) D A).re := by
  rw [cell,corr,mul_left_comm,mul_sum,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [cancel (norm_tag ho χ hz) h,tag,mul_pow,Nat.cast_pow,Nat.cast_ofNat,map_pow,
    ← mul_assoc,← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.re_ofNat,Complex.im_ofNat,zero_mul]
  ring

theorem diagonal (ho : Odd q) (D A : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1) (i : ℕ) :
    cell q D A z i i = OrbitSquare.unweighted q D A := by
  rw [cell,OrbitSquare.unweighted,mul_sum]
  refine sum_congr rfl fun χ _ => ?_
  rw [cancel (norm_tag ho χ hz) le_rfl,Nat.sub_self,pow_zero,Complex.one_re,one_mul]

theorem upper (ho : Odd q) (D A : Finset ℕ) {z : ℂ} (hz : ‖z‖ = 1)
    {i j : ℕ} (h : i ≤ j) :
    |cell q D A z i j| ≤ ‖corr q (2^(j-i)) D A‖ := by
  rw [identify ho D A hz h]
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul,norm_pow,RCLike.norm_conj,hz,one_pow,one_mul]

theorem square (u : ℂ) (H : ℕ) :
    ‖kernel H u‖^2 =
      ∑ i ∈ range H, ∑ j ∈ range H, (conj (u^i) * u^j).re := by
  have hh : ‖kernel H u‖^2 = (conj (kernel H u) * kernel H u).re := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  rw [hh,kernel,map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [mul_sum,Complex.re_sum]

def total (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (H : ℕ) :=
  ∑ χ ∈ oddSet q, ‖kernel H (tag χ z)‖^2 * (2*‖test χ A - test χ D‖^2)

theorem expand (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (H : ℕ) :
    total q D A z H = ∑ i ∈ range H, ∑ j ∈ range H, cell q D A z i j := by
  unfold total cell
  simp_rw [square,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end
end ArcGram
