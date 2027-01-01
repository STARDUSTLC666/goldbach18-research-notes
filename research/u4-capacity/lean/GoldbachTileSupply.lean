import GoldbachTileMinor

/-!
# One family of lifts works for all later choices of moduli and colours
-/

namespace TileSupply
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TilePartition TileLift TileSize TileRange TileCommon MaskCapacity

def palette (N : ℕ) (g : ℕ → ℕ) (A : Finset ℕ) :=
  ((A.image g).card:ℝ) ≤ log N ^ 2 * log (log N)

def matched (C : ℝ) (N : ℕ) (D A I : Finset ℕ) (f : ℕ → ℕ → ℕ)
    (g : ℕ → ℕ) (T : Finset Table) :=
  Tiling (rows C N) (depth N) g A T ∧ Transfer f I D (cover T) ∧
    ((A \ cover T).card:ℝ) ≤ 674 * base N

theorem supply {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ P : Family, RootPacking.packed C N D A P ∧
        ∀ I : Finset ℕ, Menu N I → ∀ g : ℕ → ℕ, palette N g A →
          ∃ T, matched C N D A I (lift P) g T := by
  filter_upwards [RootPacking.simultaneous hc,TileRange.eventual hc] with N hp hg
  intro D A hs ht
  obtain ⟨P,hP⟩ := hp D A hs ht
  refine ⟨P,hP,?_⟩
  intro I hi g hm
  have hu : common P I A ⊆ A := sdiff_subset
  obtain ⟨T,hT,h⟩ := TileGreedy.cost hg _ (TileCommon.central hP hi)
    (fun _ ha => mem_image_of_mem g (hu ha)) hm
  refine ⟨T,hT.mono hu,maps hs hP hi hT.sub,?_⟩
  rw [TileGreedy.losses hu hT.sub]
  linarith only [h,TileCommon.bound hg.1 hs hP hi]

theorem nonempty {N : ℕ} {A : Finset ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (he : 1 ≤ log (log N)) : Menu N {1} ∧ palette N (fun _ => 0) A := by
  have hp : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  refine ⟨⟨singleton_nonempty _,singleton_subset_iff.mpr (mem_Icc.mpr ⟨le_rfl,?_⟩),?_⟩,?_⟩
  · exact Nat.le_floor (by simpa using hp)
  · simpa using one_le_mul_of_one_le_of_one_le hl he
  · have hu : A.image (fun _ => (0:ℕ)) ⊆ {0} := by simp [subset_iff]
    exact (Nat.cast_le.mpr (card_le_card hu)).trans
      (by simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hl) he)

end
end TileSupply
