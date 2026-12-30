import GoldbachGraph

/-!
# Intersecting arbitrary subfamilies through a shared arithmetic label

Only insertions sharing a label with a selected deletion are charged.
The discrepancy is paid once, regardless of the number of labels.
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
open scoped Classical
noncomputable section

def contact (N q : ℕ) (X W : Finset ℕ) :=
  ProfileTransfer.cell N q (X.image (label N q)) W

theorem contact_iff {N q a : ℕ} {X W : Finset ℕ} :
    a ∈ contact N q X W ↔ a ∈ W ∧ ∃ d ∈ X, label N q d = label N q a := by
  simp [contact,ProfileTransfer.cell]

theorem cut {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, 1 ≤ q → q ≤ level N →
      ∀ X Y : Finset ℕ, X ⊆ D → Y ⊆ A →
        (X.card:ℝ) + Y.card ≤ D.card +
          ((contact N q X (balanced C N A ∩ Y)).card:ℝ) + 268 * unitError N := by
  filter_upwards [events hc] with N h
  intro D A hs ht q hq hl X Y hx hy
  let W := balanced C N A
  let U := contact N q X W
  have hu : U ∪ Y ⊆ A := union_subset (fun _ ha => (mem_core.mp
    (contact_iff.mp ha).1).1) hy
  have hi : U ∩ Y = contact N q X (W ∩ Y) := by
    ext a
    simp only [U,mem_inter,contact_iff]
    tauto
  have hn : (U.card:ℝ) + Y.card ≤ D.card + ((contact N q X (W ∩ Y)).card:ℝ) := by
    rw [← hi,hs.2.2.1]
    exact_mod_cast (card_union_add_card_inter U Y).symm.le.trans
      (Nat.add_le_add (card_le_card hu) le_rfl)
  have hx' : X ⊆ contact N q X D :=
    fun d hd => contact_iff.mpr ⟨hx hd,d,hd,rfl⟩
  have hb : (X.card:ℝ) ≤ U.card + 268 * unitError N :=
    (Nat.cast_le.mpr (card_le_card hx')).trans (h q hq hl D A hs ht _)
  linarith only [hb,hn]

def rate (C : ℝ) (N : ℕ) := coeff C * base N * (32*L N)

theorem rows_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
      ∀ W ⊆ balanced C N A, ∀ m ∈ rows N,
        (m.totient:ℝ)*ReflectedCounts.size N m W ≤ rate C N := by
  filter_upwards [AveragedRow.progression hc] with N h
  intro he A ha W hw m hm
  have hsub : atMod N m W ⊆ atMod N m (balanced C N A) := by
    intro a h'
    obtain ⟨ha',hf⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨hw ha',hf⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub))
    (Nat.cast_nonneg _)).trans (h he m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 A ha)

end
end PartialCover
