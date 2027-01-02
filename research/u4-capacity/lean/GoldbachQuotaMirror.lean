import GoldbachQuotaRows

/-!
# One score per complementary pair, with a removed midpoint and arbitrary row prices
-/

namespace QuotaMirror
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale QuotaRows

def wins (N : ℕ) (R : Finset ℕ) (z : ℕ → ℝ) (x : ℕ) :=
  N-x ∉ R ∨ z (N-x) < z x ∨ (z (N-x) = z x ∧ x < N-x)

def best (N : ℕ) (R : Finset ℕ) (z : ℕ → ℝ) :=
  R.filter fun x => x ≠ N-x ∧ wins N R z x

def prize (N : ℕ) (R : Finset ℕ) (z : ℕ → ℝ) := ∑ x ∈ best N R z, z x

def reduced (f τ : ℕ → ℝ) (x : ℕ) := max 0 (f x - τ x.minFac)

def value (C : ℝ) (N : ℕ) (R : Finset ℕ) (f τ : ℕ → ℝ) :=
  (QuotaRows.limit C N:ℝ) * (∑ p ∈ primes (sqrt N), τ p) + prize N R (reduced f τ)

variable {C : ℝ} {N : ℕ} {R A D V : Finset ℕ} {z f τ : ℕ → ℝ}

theorem pick (hs : Shape N D A) (ha : V ⊆ A) (hr : V ⊆ R) (hz : ∀ n, 0 ≤ z n) :
    ∑ x ∈ V, z x ≤ prize N R z := by
  have hx : ∀ x ∈ V, x < N := fun x h => (hs.2.1 x (ha h)).2.1
  have hi : ∀ x ∈ V, ∀ y ∈ V, x+y ≠ N := fun x h y k =>
    hs.2.2.2 x (mem_union_right _ (ha h)) y (mem_union_right _ (ha k))
  let g := fun x => if wins N R z x then x else N-x
  have hg (x : ℕ) : g x = x ∨ g x = N-x := by unfold g;split <;> simp
  refine sum_le_sum_of_injOn g ?_ (image_subset_iff.mpr ?_) ?_ (fun x _ _ => hz x)
  · intro x h y k he
    have hx' := hx _ h
    have hy' := hx _ k
    have hne := hi _ h _ k
    rcases hg x with he'|he' <;> rcases hg y with he''|he'' <;> omega
  · intro x h
    have hx' := hx _ h
    have he := hi _ h _ h
    unfold g
    split
    · exact mem_filter.mpr ⟨hr h,by omega,by assumption⟩
    · rename_i hw
      simp only [wins,not_or,not_not,not_and,not_lt] at hw
      refine mem_filter.mpr ⟨hw.1,by omega,?_⟩
      unfold wins
      rw [Nat.sub_sub_self hx'.le]
      rcases hw.2.1.eq_or_lt with he'|he'
      · have hh := hw.2.2 he'.symm
        exact Or.inr (Or.inr ⟨he',by omega⟩)
      exact Or.inr (Or.inl he')
  intro x _
  unfold g
  split
  · exact le_rfl
  · rename_i h
    exact le_of_not_gt (fun hv => h (Or.inr (Or.inl hv)))

theorem row_payment (hs : Shape N D A) (ht : Tests C N D A)
    (ha : V ⊆ A) (hτ : ∀ p, 0 ≤ τ p) :
    ∑ x ∈ V, τ x.minFac ≤ (QuotaRows.limit C N:ℝ) * ∑ p ∈ primes (sqrt N), τ p := by
  rw [← sum_fiberwise_of_maps_to (QuotaRows.index hs ha) (fun x => τ x.minFac),mul_sum]
  apply sum_le_sum
  intro p hp
  have h : ∑ x ∈ row V p, τ x.minFac = (row V p).card * τ p := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hx => congrArg τ (mem_filter.mp hx).2
  exact h.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_row hs ht ha hp)) (hτ p))

theorem upper (hs : Shape N D A) (ht : Tests C N D A) (ha : V ⊆ A) (hr : V ⊆ R)
    (f : ℕ → ℝ) (hτ : ∀ p, 0 ≤ τ p) : ∑ x ∈ V, f x ≤ value C N R f τ := by
  have hh : ∀ x ∈ V, f x ≤ τ x.minFac + reduced f τ x :=
    fun _ _ => sub_le_iff_le_add'.mp (le_max_right _ _)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (row_payment hs ht ha hτ) (pick hs ha hr (fun _ => le_max_left _ _))

theorem zero (C : ℝ) (N : ℕ) (R : Finset ℕ) (hf : ∀ x, 0 ≤ f x) :
    value C N R f (fun _ => 0) ≤ ∑ x ∈ R, f x := by
  have h : reduced f (fun _ => 0) = f := by
    funext x
    simp [reduced,hf]
  rw [value,h,sum_const_zero,mul_zero,zero_add]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => hf x)

end
end QuotaMirror
