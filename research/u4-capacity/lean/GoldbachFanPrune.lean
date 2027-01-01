import GoldbachFanMeter

/-!
# Peeling complete tables, with both incidence counts recomputed after every step
-/

namespace FanPrune
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TilePartition FanMeter

def bad (δ : ℝ) (f g : ℕ → ℕ) (M U : Finset ℕ) (x : ℕ) :=
  x ∉ M ∨ weak δ f M U x ∨ weak δ g M U x

def potential (δ : ℝ) (f g : ℕ → ℕ) (M U : Finset ℕ) :=
  ((U \ M).card:ℝ) + fee δ f M U + fee δ g M U

def dense (δ : ℝ) (f g : ℕ → ℕ) (M : Finset ℕ) (T : Finset Table) :=
  ∀ b ∈ T, 2 * ((cells b).filter (bad δ f g M (cover T))).card < (cells b).card

variable {U B M : Finset ℕ} {T : Finset Table} {δ : ℝ} {f g : ℕ → ℕ}

theorem cost (h : Disjoint B U) :
    ((B.filter (bad δ f g M (B ∪ U))).card:ℝ) ≤
      potential δ f g M (B ∪ U) - potential δ f g M U := by
  have hu : B.filter (bad δ f g M (B ∪ U)) ⊆
      (B \ M) ∪ (B.filter (weak δ f M (B ∪ U)) ∪ B.filter (weak δ g M (B ∪ U))) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rcases he with h|h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)))
  have he : (B ∪ U) \ M = (B \ M) ∪ (U \ M) := by ext;simp;tauto
  unfold potential
  rw [he,card_union_of_disjoint (h.mono sdiff_subset sdiff_subset),Nat.cast_add]
  push_cast at hi
  linarith only [hi,decrease h f M δ,decrease h g M δ]

theorem remove {b : Table} (ht : (T:Set Table).PairwiseDisjoint cells) (hb : b ∈ T) :
    cover T = cells b ∪ cover (T.erase b) ∧ Disjoint (cells b) (cover (T.erase b)) := by
  constructor
  · exact (congrArg cover (insert_erase hb)).symm.trans biUnion_insert
  · refine Finset.disjoint_left.mpr fun x hx he => ?_
    obtain ⟨c,hc,hh⟩ := mem_biUnion.mp he
    obtain ⟨hcb,hc⟩ := mem_erase.mp hc
    exact Finset.disjoint_left.mp (ht hb hc (Ne.symm hcb)) hx hh

theorem prune (hd : 0 ≤ δ) (f g : ℕ → ℕ) (M : Finset ℕ) (T : Finset Table)
    (ht : (T:Set Table).PairwiseDisjoint cells) :
    ∃ R ⊆ T, dense δ f g M R ∧
      ((cover T).card:ℝ) ≤ (cover R).card + 2 * potential δ f g M (cover T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hr : dense δ f g M T
    · have hp : 0 ≤ potential δ f g M (cover T) := by
        unfold potential
        linarith only [Nat.cast_nonneg (α:=ℝ) (cover T \ M).card,
          (bounds hd f M (cover T)).1,(bounds hd g M (cover T)).1]
      exact ⟨T,Subset.refl _,hr,le_add_of_nonneg_right (by positivity)⟩
    unfold dense at hr
    push Not at hr
    obtain ⟨b,hb,he⟩ := hr
    obtain ⟨hc,hu⟩ := remove ht hb
    have hv : T.erase b ⊆ T := erase_subset _ _
    have ht' : (↑(T.erase b):Set Table).PairwiseDisjoint cells :=
      fun _ hi _ hj => ht (hv hi) (hv hj)
    obtain ⟨R,hR,hD,h⟩ := ih _ (erase_ssubset hb) ht'
    refine ⟨R,hR.trans hv,hD,?_⟩
    rw [hc,card_union_of_disjoint hu,Nat.cast_add]
    rw [hc] at he
    have hx := Nat.cast_le (α:=ℝ) |>.mpr he
    rw [Nat.cast_mul,Nat.cast_ofNat] at hx
    linarith only [h,hx,cost (δ:=δ) (f:=f) (g:=g) (M:=M) hu]

end
end FanPrune
