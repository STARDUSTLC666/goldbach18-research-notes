import GoldbachAnchorWidths
import GoldbachAnchorHoles
import GoldbachAnchorJoin

/-!
# Counting a simultaneous exchange at every rich row
-/

namespace AnchorGain
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine AnchorJoin AnchorHoles AnchorWidths CensusRows CensusScale CensusWindow CensusBulk PrimeBand

variable {a C : ℝ} {N p r : ℕ} {A : Finset ℕ}

def Stable (C : ℝ) (N : ℕ) (A : Finset ℕ) : Prop :=
  Fits C N A ∧ ∀ B, Fits C N B →
    (∀ x ∈ B, x ∈ A ∨ ∃ a : ℝ, C+1 ≤ a ∧ a ≤ C+2 ∧ Ready a N ∧
      ∃ r ∈ dense a N, x ∈ options a N r A) → B.card ≤ A.card

theorem stable (h : Best C N A) : Stable C N A := ⟨h.1,fun B hb _ => h.2 B hb⟩

theorem eligible (hc : 0 ≤ C) (h : AnchorScale.Ready C N) (ha : a ≤ C+2)
    (hw : Ready a N) (hr : r ∈ dense a N) : Row N r (width a N) := by
  have hv := (mem_primes (sqrt_nonneg _)).mp (CensusCrop.members hw hr)
  have ht := AnchorWidths.band hc h ha hw hr
  exact ⟨hv.2,(low_width hc h ha).trans_lt ht.1,hv.1,ht.2.2⟩

theorem gain (hc : 0 ≤ C) (h : AnchorScale.Ready C N) (ha : a ≤ C+2) (ha' : C+1 ≤ a)
    (hw : Ready a N) (hf : Stable C N A) (hp : p.Prime) (hl : (p:ℝ) ≤ reach a N) :
    (rich a N A).card * ((mult A p).card - 1) ≤ (clear (width a N) A).card := by
  let m := (mult A p).card - 1
  let I := rich a N A
  let Y := width a N
  have hL := zero_lt_one.trans_le hw.log1
  have hy : 0 ≤ Y := by unfold Y width;positivity
  have hp' : (p:ℝ) ≤ Y := hl.trans (mul_le_mul_of_nonneg_right (by norm_num : (32:ℝ) ≤ 4096)
    (by positivity : 0 ≤ log N^(a+1)))
  have hb : Y ≤ sqrt N := (low_width hc h ha).trans
    ((le_self_pow₀ ((h.logs hc).1.trans (h.logs hc).2.1) (by decide : (16:ℕ) ≠ 0)).trans
      (h.root hc).1)
  have choose (r : ℕ) : ∃ S ⊆ options a N r A, r ∈ I → S.card = m := by
    by_cases hr : r ∈ I
    · have hm := (Nat.sub_le (mult A p).card 1).trans (quota hf.1 hp (hp'.trans hb))
      obtain ⟨S,hs,he⟩ := exists_subset_card_eq (hm.trans (enough hw hc ha' hf.1 hr))
      exact ⟨S,hs,fun _ => he⟩
    exact ⟨∅,empty_subset _,fun h => (hr h).elim⟩
  choose T ht hv using choose
  let X := I.biUnion T
  have row (r : ℕ) (hr : r ∈ I) : r ∈ dense a N := (mem_filter.mp hr).1
  have hs (r : ℕ) (hr : r ∈ I) (x : ℕ) (hx : x ∈ T r) :=
    AnchorHoles.free hw hf.1 (row r hr) (ht r hx)
  have hd : (I : Set ℕ).PairwiseDisjoint T := by
    intro r hr s hr' hne
    exact disjoint_left.mpr fun x hx hy => hne
      ((hs r hr x hx).1.1.2.1.symm.trans (hs s hr' x hy).1.1.2.1)
  have hx : X.card = I.card * m := by
    rw [show X = I.biUnion T by rfl,card_biUnion hd]
    exact (sum_congr rfl hv).trans (by simp)
  have dis : Disjoint (A \ clear Y A) X := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨r,hr,hy⟩ := mem_biUnion.mp hy
    exact (hs r hr x hy).1.2.2.1 (mem_sdiff.mp hx).1
  have full : Fits C N ((A \ clear Y A) ∪ X) := by
    refine safe hy hf.1 (fun r hr => eligible hc h ha hw (row r hr))
      (fun r hr x hx => (hs r hr x hx).1.1) ?_ ?_
    · intro r hr
      rw [hv r hr]
      exact freed hy hf.1 (eligible hc h ha hw (row r hr)) hp hp'
        ((AnchorWidths.band hc h ha hw (row r hr)).2.1 p hl)
    refine ⟨union_subset (sdiff_subset.trans hf.1.1.1) ?_,?_⟩
    · intro x hx
      obtain ⟨r,hr,hx⟩ := mem_biUnion.mp hx
      exact (hs r hr x hx).1.1.1
    intro x hx y hy
    rcases mem_union.mp hx with h₁|h₁ <;> rcases mem_union.mp hy with h₂|h₂
    · exact hf.1.1.2 _ (mem_sdiff.mp h₁).1 _ (mem_sdiff.mp h₂).1
    · obtain ⟨r,hr,h₂⟩ := mem_biUnion.mp h₂
      rw [add_comm]
      exact clashes (hs r hr y h₂).1 (mem_sdiff.mp h₁).1
    · obtain ⟨r,hr,h₁⟩ := mem_biUnion.mp h₁
      exact clashes (hs r hr x h₁).1 (mem_sdiff.mp h₂).1
    obtain ⟨r,hr,h₁⟩ := mem_biUnion.mp h₁
    obtain ⟨s,hs',h₂⟩ := mem_biUnion.mp h₂
    intro he
    refine (hs r hr x h₁).2 ?_
    rw [show N-x=y by omega]
    exact (spec hw (row s hs') (mem_sdiff.mp (ht s h₂)).1).2
  have hu := hf.2 _ full (by
    intro x hh
    rcases mem_union.mp hh with hh|hh
    · exact Or.inl (mem_sdiff.mp hh).1
    obtain ⟨r,hr,hh⟩ := mem_biUnion.mp hh
    exact Or.inr ⟨a,ha',ha,hw,r,row r hr,ht r hh⟩)
  rw [card_union_of_disjoint dis,hx] at hu
  have hh := card_le_card_sdiff_add_card (s:=A) (t:=clear Y A)
  change I.card * m ≤ (clear Y A).card
  omega

end
end AnchorGain
