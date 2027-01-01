import GoldbachShiftLedger

/-!
# The largest simultaneous internally supported set with weighted tests
-/

namespace ShiftCore
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftCode ShiftAnchor ShiftSlice FanBudget FanScreen TileBlock TilePartition TileSupply TileSize RootLengths RootPacking MaskCapacity ShiftPeel ShiftGeometry ShiftLocal ShiftCohort ShiftReserve

def debit (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ)
    (I : Finset Move) (w : Move → ℝ) (x : ℕ) (V : Finset ℕ) : ℝ :=
  ∑ i ∈ I, if shortfall C N k i.1 i.2 S D tag x V then w i else 0

def sound (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ)
    (I : Finset Move) (w : Move → ℝ) (V : Finset ℕ) :=
  ∀ x ∈ V, debit C N k S D tag I w x V < 1

def keep (C : ℝ) (N k : ℕ) (S D : Finset ℕ) (tag : ℕ → ℕ)
    (I : Finset Move) (w : Move → ℝ) :=
  S.filter fun x => ∃ V ⊆ S, x ∈ V ∧ sound C N k S D tag I w V

variable {C : ℝ} {N k x : ℕ} {D S V U R : Finset ℕ}
  {tag : ℕ → ℕ} {I : Finset Move} {w : Move → ℝ}

theorem decreases (hw : ∀ i ∈ I, 0 ≤ w i) (hs : U ⊆ S) (hv : V ⊆ R) :
    debit C N k S D tag I w x R ≤ debit C N k U D tag I w x V := by
  apply sum_le_sum
  intro i hi
  have h : shortfall C N k i.1 i.2 S D tag x R → shortfall C N k i.1 i.2 U D tag x V := by
    have hh : options C N k i.1 i.2 U D tag x V ⊆ options C N k i.1 i.2 S D tag x R := by
      intro z hz
      obtain ⟨hm,T,ht,hc,Y,hy,hx,hy',hf⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm,T,ht.trans hs,hc,Y,hy.trans hv,hx,hy',hf⟩
    exact fun e => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card hh)) (by positivity)) e
  split_ifs with ha hb hb
  · exact le_rfl
  · exact (hb (h ha)).elim
  · exact hw i hi
  · exact le_rfl

theorem greatest (hw : ∀ i ∈ I, 0 ≤ w i) (hs : U ⊆ S) (hv : V ⊆ U)
    (h : sound C N k U D tag I w V) : V ⊆ keep C N k S D tag I w := by
  intro x hx
  exact mem_filter.mpr ⟨hs (hv hx),V,hv.trans hs,hx,
    fun y hy => lt_of_le_of_lt (decreases hw hs (Subset.refl _)) (h y hy)⟩

theorem valid (hw : ∀ i ∈ I, 0 ≤ w i) :
    sound C N k S D tag I w (keep C N k S D tag I w) := by
  intro x hx
  obtain ⟨_,T,ht,hy,hh⟩ := mem_filter.mp hx
  exact lt_of_le_of_lt (decreases hw (Subset.refl _) (greatest hw (Subset.refl _) ht hh)) (hh x hy)

theorem mono (hw : ∀ i ∈ I, 0 ≤ w i) (hs : U ⊆ S) :
    keep C N k U D tag I w ⊆ keep C N k S D tag I w :=
  greatest hw hs (filter_subset _ _) (valid hw)

theorem excludes {P : Move → Prop} [DecidablePred P] {i : Move} (hi : i ∈ I)
    (h : (∑ z ∈ I, if P z then (1:ℝ) else 0) < 1) : ¬ P i := by
  intro he
  have hh := single_le_sum (f:=fun z => if P z then (1:ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) hi
  rw [ite_eq_left he] at hh
  exact h.not_ge hh

theorem unit (h : sound C N k S D tag I (fun _ => 1) V) (hx : x ∈ V) {i : Move} (hi : i ∈ I) :
    base N^2 ≤ ((options C N k i.1 i.2 S D tag x V).card:ℝ) * (i.1*i.2:ℝ) := by
  exact le_of_not_gt (excludes
    (P:=fun z => shortfall C N k z.1 z.2 S D tag x V) hi (h x hx))

theorem sub :
    keep C N k S D tag I (fun _ => 1) ⊆ ShiftScreen.screen C N k S D tag I := by
  intro x hx
  refine mem_sdiff.mpr ⟨(mem_filter.mp hx).1,?_⟩
  intro hh
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hh
  have h := unit (valid (w:=fun _ => (1:ℝ)) (fun _ _ => zero_le_one)) hx hi
  have hc : options C N k i.1 i.2 S D tag x (keep C N k S D tag I (fun _ => 1)) ⊆
      copies C N k i.1 i.2 S D tag x :=
    by
      intro z hz
      obtain ⟨hm,hw⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm,ShiftCohort.original z hw⟩
  exact (mem_filter.mp he).2.not_ge
    (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hc)) (by positivity)))

end
end ShiftCore
