import GoldbachArcBand

/-!
# Three short sums keep the recovery cost linear in the reciprocal radius
-/

namespace ArcTriple
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcKernel ArcGram ArcDisk ArcBudget OrbitSquare MaskCapacity
open OrbitOdd (oddSet)

def weight (H : ℕ) (u : ℂ) :=
  (conj (kernel (2*H) u) * (kernel H u * kernel H u)).re

theorem expand_weight (H : ℕ) (u : ℂ) :
    weight H u = ∑ i ∈ range H, ∑ j ∈ range H, ∑ k ∈ range (2*H),
      (conj (u^k) * u^(i+j)).re := by
  have he : kernel H u * kernel H u =
      ∑ i ∈ range H, ∑ j ∈ range H, u^(i+j) := by
    unfold kernel
    simp_rw [pow_add,← mul_sum,← sum_mul]
  rw [weight,he,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [kernel,map_sum,sum_mul,Complex.re_sum]

def value (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (H : ℕ) :=
  ∑ χ ∈ oddSet q, weight H (tag χ z) * mass D A χ

theorem expand (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (H : ℕ) :
    value q D A z H =
      ∑ i ∈ range H, ∑ j ∈ range H, ∑ k ∈ range (2*H), cell q D A z k (i+j) := by
  unfold value cell mass
  simp_rw [expand_weight,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem lower {q H : ℕ} [NeZero q] (ho : Odd q) (D A : Finset ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ j ∈ range (2*H), 1 ≤ j → ‖corr q (2^j) D A‖ ≤ B) :
    (H:ℝ)^2 * (unweighted q D A - 2*H*B) ≤ value q D A z H := by
  have hs {i j : ℕ} (hi : i ∈ range (2*H)) (hj : j ∈ range (2*H))
      (he : i ≠ j) : |cell q D A z i j| ≤ B := by
    have ha (a b : ℕ) (hg : b ∈ range (2*H)) (hl : a < b) :
        |cell q D A z a b| ≤ B :=
      (ArcGram.upper ho D A hz hl.le).trans (hf _
        (mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp hg))) (Nat.sub_pos_of_lt hl))
    rcases lt_or_gt_of_ne he with hl|hl
    · exact ha i j hj hl
    rw [ArcGram.symmetric]
    exact ha j i hi hl
  have hr (i : ℕ) (hi : i ∈ range H) (j : ℕ) (hj : j ∈ range H) :
      unweighted q D A - 2*H*B ≤
        ∑ k ∈ range (2*H), cell q D A z k (i+j) := by
    have hx : i+j ∈ range (2*H) := by simp only [mem_range] at *;omega
    have hy : ∀ k ∈ range (2*H),
        (if k=i+j then unweighted q D A else 0) - B ≤ cell q D A z k (i+j) := by
      intro k hk
      by_cases he : k=i+j
      · subst k
        rw [ite_eq_left rfl,diagonal ho D A hz]
        exact sub_le_self _ hb
      rw [ite_eq_right he,zero_sub]
      exact (abs_le.mp (hs hk hx he)).1
    have hu := sum_le_sum hy
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hu
    simpa [hx] using hu
  rw [expand]
  refine le_trans ?_ (sum_le_sum fun i hi => sum_le_sum (hr i hi))
  simp only [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem major {H : ℕ} (u : ℂ) :
    weight H u ≤ ‖kernel (2*H) u‖ * ‖kernel H u‖^2 := by
  unfold weight
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,RCLike.norm_conj,norm_mul,sq])

theorem upper {q H : ℕ} [NeZero q] (ho : Odd q) (D A : Finset ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) {δ : ℝ} (hd : 0 < δ) (hh : 4 ≤ H*δ) :
    value q D A z H ≤ 2*(H:ℝ)^3 * localEnergy q D A z δ + H/2 * total q D A z H := by
  rw [value,total,localEnergy,disk,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun χ _ => ?_
  have hp := norm_tag ho χ hz
  refine (mul_le_mul_of_nonneg_right (major (H:=H) (tag χ z)) (nonneg D A χ)).trans ?_
  by_cases he : ‖χ (2:ZMod q)-z‖ ≤ δ
  · rw [ite_eq_left he]
    have ha := mul_le_mul (ArcDisk.bound hp (2*H))
      (pow_le_pow_left₀ (norm_nonneg _) (ArcDisk.bound hp H) 2) (sq_nonneg _) (by positivity)
    have hb : ‖kernel (2*H) (tag χ z)‖ * ‖kernel H (tag χ z)‖^2 ≤ 2*(H:ℝ)^3 := by
      push_cast at ha
      exact ha.trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right hb (nonneg D A χ)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right he,mul_zero,zero_add,← mul_assoc]
  have ha : δ ≤ ‖tag χ z - 1‖ := by rw [distance χ hz];exact (lt_of_not_ge he).le
  have hb : ‖kernel (2*H) (tag χ z)‖ ≤ H/2 := by
    have ht := (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (decay hp (2*H))
    apply le_of_mul_le_mul_right _ hd
    linarith only [ht,hh]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    (nonneg D A χ)

end
end ArcTriple
