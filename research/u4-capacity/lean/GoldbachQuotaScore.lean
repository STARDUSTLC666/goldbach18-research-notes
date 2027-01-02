import GoldbachQuotaMirror

/-!
# Two computable upper bounds and a restriction estimate for their minimum
-/

namespace QuotaScore
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale QuotaRows QuotaMirror

def score (C : ℝ) (N : ℕ) (R : Finset ℕ) (f τ : ℕ → ℝ) :=
  min (cap C N R f) (value C N R f τ)

variable {C : ℝ} {N : ℕ} {R S A D V : Finset ℕ} {f τ z : ℕ → ℝ}

theorem upper (hs : Shape N D A) (ht : Tests C N D A) (ha : V ⊆ A)
    (hv : V ⊆ R) (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) (hτ : ∀ p, 0 ≤ τ p) :
    ∑ x ∈ V, f x ≤ score C N R f τ :=
  le_min (capped hs ht ha hv hf hu) (QuotaMirror.upper hs ht ha hv f hτ)

theorem total_le (C : ℝ) (N : ℕ) (R : Finset ℕ) (τ : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    score C N R f τ ≤ ∑ x ∈ R, f x :=
  (min_le_left _ _).trans (cap_le C N R hf)

theorem card (C : ℝ) (N : ℕ) (R : Finset ℕ) (τ : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) : score C N R f τ ≤ R.card := by
  have h := sum_le_sum (s:=R) (fun x _ => hu x)
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact (total_le C N R τ hf).trans h

theorem restrict_cap (C : ℝ) (N : ℕ) (S R : Finset ℕ) (hf : ∀ x, 0 ≤ f x) :
    cap C N S f ≤ cap C N R f + ∑ x ∈ S \ R, f x := by
  have h : ∀ p ∈ primes (sqrt N),
      min (QuotaRows.limit C N:ℝ) (∑ x ∈ row S p, f x) ≤
      min (QuotaRows.limit C N:ℝ) (∑ x ∈ row R p, f x) + ∑ x ∈ row (S \ R) p, f x := by
    intro p _
    rw [← min_add_add_right]
    refine le_min ((min_le_left _ _).trans (le_add_of_nonneg_right
      (sum_nonneg (fun x _ => hf x)))) ((min_le_right _ _).trans ?_)
    have hh : row S p ⊆ row R p ∪ row (S \ R) p := by
      intro x hx
      simp only [row,mem_filter,mem_union,Finset.mem_sdiff] at hx ⊢
      tauto
    have hd : Disjoint (row R p) (row (S \ R) p) := disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_filter.mp hx).1
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg hh (fun x _ _ => hf x)
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  unfold row
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hf x)

theorem restrict_value (C : ℝ) (N : ℕ) (S : Finset ℕ) (hr : R ⊆ S)
    (hf : ∀ x, 0 ≤ f x) (hτ : ∀ p, 0 ≤ τ p) :
    value C N S f τ ≤ value C N R f τ + ∑ x ∈ S \ R, f x := by
  let z := reduced f τ
  have hb : best N S z ∩ R ⊆ best N R z := by
    intro x hx
    obtain ⟨hx',hx⟩ := mem_inter.mp hx
    obtain ⟨_,hn,hw⟩ := mem_filter.mp hx'
    refine mem_filter.mpr ⟨hx,hn,?_⟩
    exact hw.imp (fun h hy => h (hr hy)) id
  have hu : best N S z \ R ⊆ S \ R :=
    sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have he : ∑ x ∈ best N S z \ R, z x ≤ ∑ x ∈ S \ R, f x := by
    have hx (x : ℕ) : z x ≤ f x := max_le (hf x) (sub_le_self _ (hτ _))
    exact (sum_le_sum (fun x _ => hx x)).trans
      (sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => hf x))
  unfold value prize
  rw [add_assoc]
  apply add_le_add le_rfl
  rw [QuotaTrack.partition _ R,add_comm]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => le_max_left _ _)) he

theorem restrict (C : ℝ) (N : ℕ) (hr : R ⊆ S) (hf : ∀ x, 0 ≤ f x) (hτ : ∀ p, 0 ≤ τ p) :
    score C N S f τ ≤ score C N R f τ + ∑ x ∈ S \ R, f x := by
  unfold score
  rw [← min_add_add_right]
  exact min_le_min (restrict_cap C N S R hf) (restrict_value C N S hr hf hτ)

end
end QuotaScore
