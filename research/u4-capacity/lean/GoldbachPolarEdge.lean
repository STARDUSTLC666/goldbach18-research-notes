import GoldbachPolarForm
import GoldbachPolarPrize

/-!
# The exact price of a uniform complex error bound
-/

namespace PolarEdge
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize

def shift (T : ℝ) (z : ℂ) := (T:ℂ) * (z / (‖z‖:ℂ))

variable {N : ℕ} {T : ℝ}

theorem short (ht : 0 ≤ T) (z : ℂ) : ‖shift T z‖ ≤ T := by
  by_cases h : z = 0
  · simp [h,shift,ht]
  have hz := norm_ne_zero_iff.mpr h
  rw [shift,norm_mul,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (norm_nonneg _),
    div_self hz,mul_one]

theorem cost (T : ℝ) (z : ℂ) : (conj z * shift T z).re = T * ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  have he : conj z * shift T z = (T:ℂ)* (‖z‖:ℂ) := by
    rw [shift,mul_left_comm,← mul_div_assoc,Complex.conj_mul']
    field_simp
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re]

def edge (D : Finset ℕ) (w : Values N) (T : ℝ) : Space N :=
  (D.card,fun i => total D i.val - shift T (w i))

theorem inside (ht : 0 ≤ T) (D : Finset ℕ) (w : Values N) :
    edge D w T ∈ box N D T := by
  refine ⟨rfl,?_⟩
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg ht]
  intro i
  change ‖total D i.val - shift T (w i) - (dataVec N D).2 i‖ ≤ T
  rw [(entries N D).2 i,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact short ht _

theorem boundary (f : StrongDual ℝ (Space N)) (D : Finset ℕ) (T : ℝ) :
    f (edge D (coef f) T) =
      (∑ k ∈ D, poly (f (atom N)) (coef f) k) - T*price (coef f) := by
  rw [represent f,eval_set]
  simp only [form,edge,mul_sub,Complex.sub_re,cost,sum_sub_distrib,PolarForm.price,mul_sum]
  ring

theorem charge {z a : ℂ} (hz : ‖a‖ ≤ T) :
    (conj z * a).re ≤ T * ‖z‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj,mul_comm]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

end
end PolarEdge
