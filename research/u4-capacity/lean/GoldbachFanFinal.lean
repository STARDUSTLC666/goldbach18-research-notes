import GoldbachFanInterior

/-!
# One successful choice of weights and labels suffices
-/

namespace FanFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScreen FanBudget TileBlock TilePartition TileSize TilePrimes TileCommon TileSupply TileLift MaskCapacity FanInterior

def Remaining : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ w Z, FanVote.weights N w ∧ cheap N D Z ∧
      ∃ I g, Menu N I ∧ palette N g A ∧
        ∀ f R, inside C N D A w Z I g f R →
          (R.card:ℝ)*volume C N ≤ B*scale N

theorem necessary (h : Published) : Remaining := by
  intro C hc
  obtain ⟨B,hB,h⟩ := FanReduction.necessary h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [h,ProfileSquares.asymptotics] with N hn hp
  intro he D A hs ht
  obtain ⟨hi,hg⟩ := TileSupply.nonempty (A:=A) hp.1 hp.2.1 hp.2.2.1
  refine ⟨_,_,FanVote.uniform hi.2.1 hi.1,canonical C N D,_,_,hi,hg,?_⟩
  intro f R hr
  exact hn he _ _ hs ht _ _ (hr.1.mono inter_subset_left) hr.2.1

theorem sufficient (h : Remaining) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hh⟩ := h C hc
  have hp : 0 < charge C := by unfold charge; positivity
  refine ⟨B+(charge C+1358),by positivity,?_⟩
  filter_upwards [hh,FanInterior.supply hc] with N h₁ h₂
  intro he D A hs ht
  obtain ⟨w,Z,hw,hz,I,g,hi,hg,h⟩ := h₁ he D A hs ht
  obtain ⟨f,hf⟩ := h₂ _ _ hs ht
  obtain ⟨R,hR,h₀⟩ := hf _ _ hw hz _ hi _ hg
  rw [add_mul]
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (h₀.trans (add_le_add (h f R hR) le_rfl))

theorem equivalent : Published ↔ Remaining := ⟨necessary,sufficient⟩

end
end FanFinal
