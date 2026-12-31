import GoldbachRareLoss

/-!
# Retained prime pairs at targets other than the original even integer
-/

namespace RareSurvivors
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareTail RareLoss

def kept (D : Finset ℕ) (y : ℕ) :=
  (representations y).filter fun x => x ∉ D ∧ y-x ∉ D

theorem contains {D A : Finset ℕ} {N y x : ℕ} (hy : y ≤ N) (hx : x ∈ kept D y) :
    x ∈ (original N \ D) ∪ A ∧ y-x ∈ (original N \ D) ∪ A ∧ x+(y-x)=y := by
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨hp,hq⟩ := mem_filter.mp he
  obtain ⟨hx,hp⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioo.mp hx
  exact ⟨mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr
    ⟨ha,hb.trans_le hy⟩,hp⟩,h₁⟩),mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_Ioo.mpr ⟨hq.one_lt,by omega⟩,hq⟩,h₂⟩),by omega⟩

theorem center {D A : Finset ℕ} {N : ℕ} (hs : Shape N D A) : kept D N = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨h₁,h₂,he⟩ := contains (A:=A) le_rfl hx
  exact hs.2.2.2 _ h₁ _ h₂ he

theorem cost (D : Finset ℕ) (y : ℕ) :
    (representations y).card ≤ (kept D y).card + 2 * (lost D y).card := by
  let Q := (lost D y).image (fun x => y-x)
  have hi : representations y ⊆ kept D y ∪ (lost D y ∪ Q) := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_filter.mp hx
    obtain ⟨hx',hp⟩ := mem_filter.mp hp
    have he := (mem_Ioo.mp hx').2
    by_cases h₁ : x ∈ D
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h₁,hq⟩))
    by_cases h₂ : y-x ∈ D
    · have h₃ : y-(y-x) = x := by omega
      have h₄ : y-x ∈ lost D y := mem_filter.mpr ⟨h₂,by rw [h₃]; exact hp⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨y-x,h₄,h₃⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hx,h₁,h₂⟩)
  have hh : Q.card ≤ (lost D y).card := card_image_le
  have he := (card_le_card hi).trans (card_union_le _ _)
  have hf := card_union_le (lost D y) Q
  omega

theorem loss {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ k : ℕ, ∃ E ⊆ range N, (E.card:ℝ) ≤ N / (log N)^k ∧
      ∀ y < N, y ∉ E → ((representations y).card:ℝ) ≤
        (kept D y).card + 2 * price C k * scale N := by
  filter_upwards [RareTail.few hc,cutoff_small] with N h h₀
  intro D A hs ht k
  refine ⟨exceptional C N k D,filter_subset _ _,h D A hs ht _ (Or.inl (Subset.refl _)) k,?_⟩
  intro y hy he
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (cost D y)
  push_cast at hh
  linarith only [hh,RareLoss.point h₀ hy he]

end
end RareSurvivors
