import GoldbachFanPool

/-!
# Charging a sparse fibre only once, even as the remaining degrees decrease
-/

namespace FanMeter
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section


def degree (f : ℕ → ℕ) (U : Finset ℕ) (p : ℕ) : ℝ := (U.filter fun x => f x = p).card

def fee (δ : ℝ) (f : ℕ → ℕ) (M U : Finset ℕ) :=
  ∑ p ∈ M.image f, min (degree f U p) (δ * degree f M p)

def weak (δ : ℝ) (f : ℕ → ℕ) (M U : Finset ℕ) (x : ℕ) :=
  degree f U (f x) ≤ δ * degree f M (f x)

variable {U B M : Finset ℕ} {δ : ℝ} {f : ℕ → ℕ}

theorem count (f : ℕ → ℕ) (U P : Finset ℕ) :
    ∑ p ∈ P, degree f U p = ((U.filter fun x => f x ∈ P).card:ℝ) := by
  rw [← sum_card_fiberwise_eq_card_filter,Nat.cast_sum]
  rfl

theorem bounds (hd : 0 ≤ δ) (f : ℕ → ℕ) (M U : Finset ℕ) :
    0 ≤ fee δ f M U ∧ fee δ f M U ≤ δ*M.card := by
  constructor
  · exact sum_nonneg fun _ _ => le_min (Nat.cast_nonneg _) (mul_nonneg hd (Nat.cast_nonneg _))
  · unfold fee
    have he : ∑ p ∈ M.image f, degree f M p = M.card := by
      rw [count,filter_true_of_mem (fun _ hx => mem_image_of_mem f hx)]
    rw [← he,mul_sum]
    exact sum_le_sum fun _ _ => min_le_right _ _

theorem decrease (h : Disjoint B U) (f : ℕ → ℕ) (M : Finset ℕ) (δ : ℝ) :
    ((B.filter (weak δ f M (B ∪ U))).card:ℝ) ≤ fee δ f M (B ∪ U) - fee δ f M U := by
  let P := (M.image f).filter (fun p => degree f (B ∪ U) p ≤ δ * degree f M p)
  have he : B.filter (weak δ f M (B ∪ U)) ⊆ B.filter (fun x => f x ∈ P) := by
    intro x hx
    obtain ⟨hb,hw⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hb,mem_filter.mpr ⟨?_,hw⟩⟩
    by_contra hn
    have hz : M.filter (fun y => f y = f x) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun y hy => hn (mem_image.mpr ⟨y,mem_filter.mp hy⟩)
    have ht : 0 < ((B ∪ U).filter fun y => f y = f x).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_union_left _ hb,rfl⟩⟩
    unfold weak degree at hw
    rw [hz,card_empty,Nat.cast_zero,mul_zero] at hw
    exact (Nat.cast_pos.mpr ht).not_ge hw
  refine (Nat.cast_le.mpr (card_le_card he)).trans ?_
  rw [← count,fee,fee,← sum_sub_distrib]
  unfold P
  rw [sum_filter]
  refine sum_le_sum fun p _ => ?_
  have hadd : degree f (B ∪ U) p = degree f B p + degree f U p := by
    rw [degree,filter_union,card_union_of_disjoint (disjoint_filter_filter h),Nat.cast_add]
    rfl
  have ht : degree f U p ≤ degree f (B ∪ U) p :=
    hadd.symm ▸ le_add_of_nonneg_left (show 0 ≤ degree f B p from Nat.cast_nonneg _)
  split
  · rename_i hw
    rw [min_eq_left hw,min_eq_left (ht.trans hw),hadd,add_sub_cancel_right]
  exact sub_nonneg.mpr (min_le_min_right _ ht)

end
end FanMeter
