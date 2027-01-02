import GoldbachCensusRows

/-!
# Simultaneous selection up to the exact integer budget in each row
-/

namespace CensusSelect
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows

def bounded (C : ℝ) (N : ℕ) (U : Finset ℕ) : Prop :=
  ∀ p ∈ factors N, (row U p).card ≤ cap C N

variable {N : ℕ} {C : ℝ} {U V X : Finset ℕ}

theorem bounded.mono (h : bounded C N V) (hu : U ⊆ V) : bounded C N U :=
  fun p hp => (card_le_card (CensusRows.mono hu p)).trans (h p hp)

theorem choose (h : U ⊆ columns N) (hx : X ⊆ U) (hb : bounded C N X) :
    ∃ A, X ⊆ A ∧ A ⊆ U ∧ bounded C N A ∧ A.card = roomIn C N U := by
  have hl (p : ℕ) : ∃ T ⊆ row U p, p ∈ factors N →
      row X p ⊆ T ∧ T.card = min (cap C N) (row U p).card := by
    by_cases hp : p ∈ factors N
    · have ht := CensusRows.mono hx p
      obtain ⟨T,ha,hs,he⟩ := exists_subsuperset_card_eq ht
        (le_min (hb p hp) (card_le_card ht)) (min_le_right _ _)
      exact ⟨T,hs,fun _ => ⟨ha,he⟩⟩
    exact ⟨∅,empty_subset _,fun hd => (hp hd).elim⟩
  choose T ht hv using hl
  let A := (factors N).biUnion T
  have hf {p n : ℕ} (hm : n ∈ T p) : n ∈ U ∧ n.minFac = p := mem_filter.mp (ht p hm)
  have hd : (factors N : Set ℕ).PairwiseDisjoint T := by
    intro p _ q _ hne
    exact disjoint_left.mpr fun n hp hq => hne ((hf hp).2.symm.trans (hf hq).2)
  refine ⟨A,?_,?_,?_,?_⟩
  · intro n hn
    have hp := in_range (h (hx hn))
    exact mem_biUnion.mpr ⟨_,hp,(hv _ hp).1 (mem_filter.mpr ⟨hn,rfl⟩)⟩
  · intro n hn
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hn
    exact (hf hp).1
  · intro p hp
    have hr : row A p ⊆ T p := by
      intro n hn
      obtain ⟨ha,he⟩ := mem_filter.mp hn
      obtain ⟨q,_,hq⟩ := mem_biUnion.mp ha
      rwa [← he,(hf hq).2]
    exact (card_le_card hr).trans ((hv _ hp).2.trans_le (min_le_left _ _))
  unfold A
  rw [card_biUnion hd,roomIn]
  exact sum_congr rfl fun p hp => (hv p hp).2

theorem size (h : U ⊆ columns N) (hb : bounded C N U) : U.card = roomIn C N U := by
  conv_lhs => rw [← maps h]
  exact sum_congr rfl fun p hp => (min_eq_right (hb p hp)).symm

theorem monotone (C : ℝ) (N : ℕ) (hu : U ⊆ V) :
    roomIn C N U ≤ roomIn C N V :=
  sum_le_sum fun p _ => min_le_min le_rfl (card_le_card (CensusRows.mono hu p))

theorem discard (C : ℝ) (N : ℕ) (U : Finset ℕ) (R : Finset ℕ) :
    roomIn C N U ≤ roomIn C N (U.filter fun x => x.minFac ∉ R) + R.card * cap C N := by
  let W := U.filter fun x => x.minFac ∉ R
  let P := factors N
  have hu : P ⊆ (P \ R) ∪ R := by
    intro x hx
    by_cases hh : x ∈ R
    · exact mem_union_right _ hh
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hh⟩)
  let f := fun p => min (cap C N) (row U p).card
  have hp : (∑ p ∈ P \ R, f p) ≤ roomIn C N W := by
    refine (sum_le_sum (g:=fun p => min (cap C N) (row W p).card) ?_).trans
      (sum_le_sum_of_subset sdiff_subset)
    intro p hp
    refine min_le_min le_rfl (card_le_card ?_)
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hn,by rw [he];exact (mem_sdiff.mp hp).2⟩,he⟩
  have ht : (∑ p ∈ R, f p) ≤ R.card * cap C N := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s:=R) (f:=f) (g:=fun _ => cap C N) fun _ _ => min_le_left _ _)
  have hr := sum_le_sum_of_subset (f:=f) hu
  rw [sum_union sdiff_disjoint] at hr
  exact hr.trans (Nat.add_le_add hp ht)

end
end CensusSelect
