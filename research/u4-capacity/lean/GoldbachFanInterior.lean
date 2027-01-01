import GoldbachFanScreen

/-!
# Repack entirely inside the surviving set and retain simultaneous transfers
-/

namespace FanInterior
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScreen FanBudget TileBlock TilePartition TileSize TilePrimes TileCommon TileSupply TileLift MaskCapacity

def inside (C : ℝ) (N : ℕ) (D A : Finset ℕ) (w : ℕ → ℝ) (Z : ℕ → Finset ℕ)
    (I : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (R : Finset Table) :=
  Tiling (rows C N) (depth N) g (A ∩ eligible C N D w Z) R ∧
    robust C N R ∧ Transfer f I D (cover R)

theorem supply {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ f, ∀ w Z, FanVote.weights N w → cheap N D Z →
      ∀ I, Menu N I → ∀ g, palette N g A →
      ∃ R, inside C N D A w Z I g f R ∧
        (D.card:ℝ) ≤ R.card * (volume C N:ℝ) + (charge C + 1358) * scale N := by
  filter_upwards [RootPacking.simultaneous hc,TileRange.eventual hc,ProfileSquares.asymptotics,
    FanScreen.outside hc,FanBudget.reduce hc] with N hp hg hn ho hr
  intro D A hs ht
  obtain ⟨P,hP⟩ := hp D A hs ht
  refine ⟨lift P,?_⟩
  intro w Z hw hz I hi g hm
  let U := common P I A ∩ eligible C N D w Z
  have hU : U ⊆ common P I A := inter_subset_left
  have hu : U ⊆ A := hU.trans sdiff_subset
  have hx : A \ U ⊆ (A \ common P I A) ∪ (A \ eligible C N D w Z) := by
    intro x hh
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hh
    by_cases h : x ∈ common P I A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,fun he => hb (mem_inter.mpr ⟨h,he⟩)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  obtain ⟨T,hT,hl⟩ := TileGreedy.cost hg U (hU.trans (central hP hi))
    (fun _ ha => mem_image_of_mem g (hu ha)) hm
  obtain ⟨R,hR,hd,hR',he⟩ := hr _ _ hs (pass ht) _ _ (hT.mono hu)
  have ht' : Tiling (rows C N) (depth N) g U R :=
    ⟨hR'.1,fun b hb => hT.2 b (hR hb)⟩
  have hi' : U ⊆ A ∩ eligible C N D w Z := subset_inter hu inter_subset_right
  refine ⟨R,⟨ht'.mono hi',hd,maps hs hP hi (ht'.sub.trans hU)⟩,?_⟩
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hx).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  have h₁ := hv.trans (add_le_add (TileCommon.bound hg.1 hs hP hi) (ho _ _ hs ht w Z hw hz))
  have h₂ : ((A \ cover T).card:ℝ) + (cover T).card = D.card := by
    rw [hs.2.2.1]
    exact_mod_cast card_sdiff_add_card_eq_card (hT.sub.trans hu)
  rw [TileGreedy.losses hu hT.sub,TileVolume.count hT,← card_sdiff_add_card_eq_card hR,
    Nat.cast_mul,Nat.cast_add] at h₂
  have h₃ : base N ≤ scale N := by
    rw [← base_scale]
    exact le_mul_of_one_le_left (base_nonneg hn.2.1) hn.2.2.1
  have h₄ : loss N ≤ base N := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hn.2.2.1) (by have := hg.1;positivity)
  linarith only [h₁,h₂,h₃,h₄,he,hl]

end
end FanInterior
