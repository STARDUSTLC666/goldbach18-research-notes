import GoldbachRootRows

/-!
# Eliminate cheap fractional covers and insist on high degree in two chosen families
-/

namespace RootReduction
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths PackingMenu RootPacking RootCost RootRows PairedAsymptotic

def cheap (C : ℝ) (N : ℕ) (U A : Finset ℕ) : Prop :=
  ∃ I ⊆ moduli N, I.Nonempty ∧ ∃ p : Prices,
    covers C N U A I p ∧ cost C N U A I p ≤ I.card * scale N

def hard (C : ℝ) (N : ℕ) (V A : Finset ℕ) : Prop :=
  ∀ U ⊆ V, V.card ≤ 2*U.card → ¬ cheap C N U A

def both (N : ℕ) (P : ℕ → Finset Edge) (I J Z : Finset ℕ) :=
  thin N P I (thin N P J Z)

theorem discount {C : ℝ} {N : ℕ} {D A U I : Finset ℕ} {P : ℕ → Finset Edge} {p : Prices}
    (hp : packed C N D A P) (hu : U ⊆ D) (hi : I ⊆ moduli N) (hne : I.Nonempty)
    (hc : covers C N U A I p) {δ : ℝ}
    (hd : cost C N U A I p ≤ (1-δ) * I.card * U.card) :
    δ * U.card ≤ RootPacking.error N := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hne) : (0:ℝ) < I.card)
  linarith only [fractional hp hu hi hc,hd]

theorem sharp {C : ℝ} {N : ℕ} {D A U : Finset ℕ} {P : ℕ → Finset Edge}
    (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hp : packed C N D A P) (hu : U ⊆ D) (hc : cheap C N U A) :
    (U.card:ℝ) ≤ 672 * scale N := by
  obtain ⟨I,hi,hne,p,hc,hd⟩ := hc
  obtain ⟨h₁,h₂⟩ := RootRows.price hl hll
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hne) : (0:ℝ) < I.card)
  linarith only [fractional hp hu hi hc,hd,
    mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg (α:=ℝ) I.card)]

theorem discard {C : ℝ} {N : ℕ} {D A Z I : Finset ℕ} {P : ℕ → Finset Edge}
    (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) (hp : packed C N D A P)
    (hz : Z ⊆ D) (hi : I ⊆ moduli N) (hne : I.Nonempty) :
    (Z.card:ℝ) ≤ (thin N P I Z).card + 671 * scale N := by
  have hu : Z \ thin N P I Z ⊆ D \ thin N P I D := by
    unfold thin
    grind
  have h := (Nat.cast_le.mpr (card_le_card hu)).trans
    ((RootRows.loss hp hi hne).trans (RootRows.price hl hll).2)
  have he : ((Z \ thin N P I Z).card:ℝ) + (thin N P I Z).card = Z.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show thin N P I Z ⊆ Z from filter_subset _ _)
  linarith only [h,he]

theorem retained {C : ℝ} {N : ℕ} {D A Z I J : Finset ℕ} {P : ℕ → Finset Edge}
    (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) (hp : packed C N D A P)
    (hz : Z ⊆ D) (hi : I ⊆ moduli N) (hne : I.Nonempty)
    (hj : J ⊆ moduli N) (hne' : J.Nonempty) :
    (Z.card:ℝ) ≤ (both N P I J Z).card + 1342 * scale N := by
  have h₁ := discard hl hll hp hz hj hne'
  have hu : thin N P J Z ⊆ Z := filter_subset _ _
  have h₂ := discard hl hll hp (hu.trans hz) hi hne
  unfold both
  linarith only [h₁,h₂]

theorem alternative {C : ℝ} {N : ℕ} {D A V : Finset ℕ} {P : ℕ → Finset Edge}
    (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) (hp : packed C N D A P) (hv : V ⊆ D) :
    (V.card:ℝ) ≤ 1344 * scale N ∨ hard C N V A := by
  refine or_iff_not_imp_left.mpr fun hlarge U hu hsize hc => ?_
  have hs : (V.card:ℝ) ≤ 2 * (U.card:ℝ) := by exact_mod_cast hsize
  exact hlarge (by linarith only [hs,sharp hl hll hp (hu.trans hv) hc])

end
end RootReduction
