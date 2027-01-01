import GoldbachTilePartition

/-!
# The uncovered set costs at most three units per colour
-/

namespace TileGreedy
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSize TileRange TilePartition ProfileTransfer MaskCapacity

theorem pack {C : ℝ} {N : ℕ} {A J : Finset ℕ} {g : ℕ → ℕ} (hg : good C N)
    (U : Finset ℕ) (hu : U ⊆ balanced C N A) (hj : ∀ a ∈ U, g a ∈ J) :
    ∃ T, Tiling (rows C N) (depth N) g U T ∧
      ((U \ cover T).card:ℝ) ≤ J.card * (3 * unitError N) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases h : (U.card:ℝ) ≤ J.card * (3 * unitError N)
    · exact ⟨∅,by simp [Tiling],by simpa [cover]⟩
    obtain ⟨b,hb,hc⟩ := TilePartition.select hg hu hj (lt_of_not_ge h)
    have hn := hb.occupied hg.2.2.1 hg.2.2.2.1
    obtain ⟨T,ht,hh⟩ := ih (U \ cells b) (sdiff_ssubset hb.2.2.2 hn)
      (sdiff_subset.trans hu) (fun a ha => hj a (mem_sdiff.mp ha).1)
    refine ⟨insert b T,ht.add hb hc,?_⟩
    have he : U \ cover (insert b T) = (U \ cells b) \ cover T := by
      ext
      simp [cover]
      tauto
    rwa [he]

theorem cost {C : ℝ} {N : ℕ} {A J : Finset ℕ} {g : ℕ → ℕ} (hg : good C N)
    (U : Finset ℕ) (hu : U ⊆ balanced C N A) (hj : ∀ a ∈ U, g a ∈ J)
    (hm : (J.card:ℝ) ≤ log N ^ 2 * log (log N)) :
    ∃ T, Tiling (rows C N) (depth N) g U T ∧ ((U \ cover T).card:ℝ) ≤ 3*base N := by
  obtain ⟨T,ht,h⟩ := pack hg U hu hj
  have hp := hg.1
  have he : 0 ≤ unitError N := by unfold unitError; positivity
  refine ⟨T,ht,h.trans ((mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_)⟩
  rw [← price_identity hp]
  ring

theorem losses {U V W : Finset ℕ} (hv : V ⊆ U) (hw : W ⊆ V) :
    ((U \ W).card:ℝ) = ((U \ V).card:ℝ) + ((V \ W).card:ℝ) := by
  have he := card_sdiff_add_card_eq_card (hw.trans hv)
  have hf := card_sdiff_add_card_eq_card hv
  have hg := card_sdiff_add_card_eq_card hw
  exact_mod_cast (by omega : (U \ W).card = (U \ V).card + (V \ W).card)

end
end TileGreedy
