import GoldbachFanIncidence

/-!
# Only the persistent subfamily remains for the official bound
-/

namespace FanReduction
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanBudget FanScale FanVolume TileBlock TilePartition TileSize TilePrimes MaskCapacity

def Persistent : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → ∀ g T,
      Tiling (rows C N) (depth N) g A T → robust C N T →
        (T.card:ℝ)*volume C N ≤ B*scale N

theorem necessary (h : Published) : Persistent := by
  intro C hc
  obtain ⟨B,H,hB,_,hh⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop H)] with N hn
  intro he D A hs ht g T hT _
  have hu := hh N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
  rw [hs.2.2.1] at hu
  rw [← Nat.cast_mul,← TileVolume.count hT]
  exact (Nat.cast_le.mpr (card_le_card hT.sub)).trans (hu.trans_eq (by unfold scale;ring))

theorem residual {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ g T, Tiling (rows C N) (depth N) g A T ∧ robust C N T ∧
        (D.card:ℝ) ≤ T.card * (volume C N:ℝ) + (charge C + 674) * scale N := by
  filter_upwards [TileSupply.supply hc,reduce hc,ProfileSquares.asymptotics] with N hu hr hn
  intro D A hs ht
  obtain ⟨_,_,h⟩ := hu D A hs ht
  obtain ⟨hi,hg⟩ := TileSupply.nonempty (A:=A) hn.1 hn.2.1 hn.2.2.1
  obtain ⟨T,hT,_,hl⟩ := h _ hi _ hg
  obtain ⟨R,hr',hd,hR,hh⟩ := hr D A hs (pass ht) _ _ hT
  refine ⟨_,R,hR,hd,?_⟩
  have he : ((A \ cover T).card:ℝ) + (cover T).card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hT.sub
  rw [TileVolume.count hT,← card_sdiff_add_card_eq_card hr',Nat.cast_mul,Nat.cast_add] at he
  have hb : base N ≤ scale N := by
    rw [← base_scale]
    exact le_mul_of_one_le_left (base_nonneg hn.2.1) hn.2.2.1
  rw [hs.2.2.1]
  linarith only [he,hh,hb,hl]

theorem sufficient (h : Persistent) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hh⟩ := h C hc
  have hp : 0 < charge C := by unfold charge; positivity
  refine ⟨B+(charge C+674),by positivity,?_⟩
  filter_upwards [hh,residual hc] with N h₁ h₂
  intro he D A hs ht
  obtain ⟨g,T,hT,hr,h₀⟩ := h₂ D A hs ht
  rw [add_mul]
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (h₀.trans (add_le_add (h₁ he D A hs ht g T hT hr) le_rfl))

theorem equivalent : Published ↔ Persistent := ⟨necessary,sufficient⟩

end
end FanReduction
