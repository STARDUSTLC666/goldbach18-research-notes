import GoldbachArcBudget

/-!
# A nonnegative trigonometric weight for a disk on the unit circle
-/

namespace ArcKernel
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

def kernel (H : ℕ) (u : ℂ) := ∑ j ∈ range H, u^j

theorem unroll {u : ℂ} (hu : ‖u‖ = 1) (j : ℕ) :
    ‖u^j - 1‖ ≤ (j:ℝ)*‖u-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : u^(j+1)-1 = (u^j-1)*u+(u-1) := by rw [pow_succ];ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hu,mul_one,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih le_rfl

theorem amplify {H : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    (hd : ∀ j ∈ range H, (j:ℝ)*‖u-1‖ ≤ 1/2) : (H:ℝ)^2 ≤ 4*‖kernel H u‖^2 := by
  have he : ‖kernel H u - (H:ℂ)‖ ≤ (H:ℝ)*(1/2) := by
    have ha := norm_sum_le (range H) (fun j => u^j - 1)
    have hb := ha.trans (sum_le_sum (s:=range H) (fun j hj => (unroll hu j).trans (hd j hj)))
    simpa only [kernel,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] using hb
  have hh : (H:ℝ) ≤ 2*‖kernel H u‖ := by
    have hl := norm_sub_le (kernel H u) (kernel H u-(H:ℂ))
    rw [sub_sub_cancel,Complex.norm_natCast] at hl
    linarith only [hl,he]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2).trans_eq (by ring)

theorem unit {u : ℂ} (hu : ‖u‖ = 1) : conj u * u = 1 := by
  rw [Complex.conj_mul',hu]
  norm_num

def tag {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) := conj z * χ (2:ZMod q)

theorem norm_two {q : ℕ} [NeZero q] (ho : Odd q) (χ : DirichletCharacter ℂ q) :
    ‖χ (2:ZMod q)‖ = 1 := by
  have h : IsUnit (2:ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
  exact χ.unit_norm_eq_one h.unit

theorem norm_tag {q : ℕ} [NeZero q] (ho : Odd q) (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖tag χ z‖ = 1 := by
  rw [tag,norm_mul,RCLike.norm_conj,hz,norm_two ho,one_mul]

theorem distance {q : ℕ} (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖tag χ z-1‖ = ‖χ (2:ZMod q)-z‖ := by
  have he : tag χ z-1 = conj z * (χ (2:ZMod q)-z) := by
    rw [tag,mul_sub,unit hz]
  rw [he,norm_mul,RCLike.norm_conj,hz,one_mul]

end
end ArcKernel
