import GoldbachTileGreedy

/-!
# A common domain for any small family of tested moduli
-/

namespace TileCommon
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open RootPacking RootLengths ProfileTransfer PackingMenu MaskCapacity

abbrev Family := ℕ → Finset Edge
def hits (P : Family) (q : ℕ) := (P q).image Prod.snd
def missing (P : Family) (I A : Finset ℕ) := I.biUnion fun q => A \ hits P q
def common (P : Family) (I A : Finset ℕ) := A \ missing P I A

def Menu (N : ℕ) (I : Finset ℕ) :=
  I.Nonempty ∧ I ⊆ moduli N ∧ (I.card:ℝ) ≤ log N * log (log N)

variable {C : ℝ} {N q a : ℕ} {D A I : Finset ℕ} {P : Family}

theorem hit (ha : a ∈ common P I A) (hq : q ∈ I) : a ∈ hits P q := by
  obtain ⟨ha,hu⟩ := mem_sdiff.mp ha
  exact of_not_not fun he => hu (mem_biUnion.mpr ⟨q,hq,mem_sdiff.mpr ⟨ha,he⟩⟩)

theorem sub (hp : packed C N D A P) (hq : q ∈ moduli N) :
    hits P q ⊆ balanced C N A := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact ((hp.2 q hq).1.2.2 e he).2.1

theorem central (hp : packed C N D A P) (hi : Menu N I) :
    common P I A ⊆ balanced C N A := by
  obtain ⟨q,hq⟩ := hi.1
  exact fun _ ha => sub hp (hi.2.1 hq) (hit ha hq)

theorem single (hs : Shape N D A) (hp : packed C N D A P) (hq : q ∈ moduli N) :
    ((A \ hits P q).card:ℝ) ≤ error N := by
  have hu : hits P q ⊆ A := fun _ ha => (mem_core.mp (sub hp hq ha)).1
  have he : ((A \ hits P q).card:ℝ) + (hits P q).card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hu
  obtain ⟨hm,h⟩ := hp.2 q hq
  have ht : (hits P q).card = (P q).card := card_image_iff.mpr hm.2.1
  rw [ht] at he
  rw [hs.2.2.1] at h
  linarith only [h,he]

theorem bound (hl : 1 ≤ log N) (hs : Shape N D A) (hp : packed C N D A P) (hi : Menu N I) :
    ((A \ common P I A).card:ℝ) ≤ 671 * base N := by
  have hu : A \ common P I A ⊆ missing P I A := by
    intro a ha
    obtain ⟨ha,h⟩ := mem_sdiff.mp ha
    exact of_not_not fun ht => h (mem_sdiff.mpr ⟨ha,ht⟩)
  have hn : 0 ≤ error N := by unfold error unitError; positivity
  calc
    _ ≤ ∑ q ∈ I, ((A \ hits P q).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)
    _ ≤ ∑ _q ∈ I, error N := sum_le_sum fun _ hq => single hs hp (hi.2.1 hq)
    _ ≤ log N * log (log N) * error N := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hi.2.2 hn
    _ = _ := by rw [← TileRange.price_identity hl,error];ring

end
end TileCommon
