import GoldbachFanSupply

/-!
# Discard candidates having a partner and fill out the deletion set
-/

namespace FanAvoid
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool FanSupply

def paired (N : ℕ) (U : Finset ℕ) := U.filter fun x => x < N ∧ N-x ∈ U
def hits (a : ℝ) (N : ℕ) := paired N (candidates a N)
def clean (a : ℝ) (N : ℕ) := pool a N \ insert N (hits a N)

variable {a : ℝ} {N : ℕ}

theorem sub : clean a N ⊆ pool a N := sdiff_subset

theorem cost (a : ℝ) (N : ℕ) :
    ((pool a N).card:ℝ) ≤ (clean a N).card + ((hits a N).card:ℝ) + 1 := by
  have he := (card_le_card_sdiff_add_card (s:=pool a N) (t:=insert N (hits a N))).trans
    (Nat.add_le_add_left (card_insert_le _ _) _)
  rw [add_assoc]
  exact_mod_cast he

theorem realize {A : Finset ℕ} (ha : A ⊆ clean a N)
    (hc : (hits a N).card ≤ A.card) (hs : (pool a N).card ≤ (original N).card) :
    ∃ D, Shape N D A := by
  obtain ⟨D,hd,hu,he⟩ := exists_subsuperset_card_eq
    (s:=(hits a N) ∩ original N) inter_subset_right
    ((card_le_card inter_subset_left).trans hc) ((card_le_card (ha.trans sub)).trans hs)
  have ha' (x : ℕ) (hx : x ∈ A) :
      2 ≤ x ∧ x < N ∧ ¬x.Prime ∧ x ∉ hits a N := by
    obtain ⟨ht,hv⟩ := mem_sdiff.mp (ha hx)
    obtain ⟨hx₁,hx₂,hp,_⟩ := props ht
    rw [mem_insert,not_or] at hv
    exact ⟨hx₁,lt_of_le_of_ne hx₂ hv.1,hp,hv.2⟩
  have all (x : ℕ) (hx : x ∈ (original N \ D) ∪ A) :
      x < N ∧ x ∈ candidates a N ∧ x ∉ hits a N := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨ho,hn⟩ := mem_sdiff.mp h
      obtain ⟨hm,hp⟩ := mem_filter.mp ho
      have hl := (mem_Ioo.mp hm).2
      exact ⟨hl,mem_union_left _ (Nat.mem_primesLE.mpr ⟨hl.le,hp⟩),
        fun hh => hn (hd (mem_inter.mpr ⟨hh,ho⟩))⟩
    · exact ⟨(ha' x h).2.1,mem_union_right _ (sub (ha h)),(ha' x h).2.2.2⟩
  refine ⟨D,?_,?_,he,?_⟩
  · intro p hp
    obtain ⟨hh,he'⟩ := mem_filter.mp (hu hp)
    exact ⟨he',(mem_Ioo.mp hh).2⟩
  · intro x hx
    obtain ⟨ht,hx',hp,_⟩ := ha' x hx
    exact ⟨ht,hx',hp⟩
  · intro _ x hx y hy hh
    obtain ⟨hl,hm,he'⟩ := all x hx
    exact he' (mem_filter.mpr ⟨hm,hl,show N - x ∈ candidates a N by
      rw [show N-x = y by omega]; exact (all y hy).2.1⟩)

end
end FanAvoid
