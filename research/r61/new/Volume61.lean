import Masks61
/-! Compute the exact size of a disjoint union of complete labelled
tables without enumerating the free actions. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
namespace Goldbach18.Masks61
open Finset

def probes : List Slot := [12,20,22,24,34,35]
def Apart (p q : Pattern) := ∃ i ∈ probes,
  mask p i ≠ 0 ∧ mask q i ≠ 0 ∧ mask p i ≠ mask q i
instance (p q : Pattern) : Decidable (Apart p q) := by unfold Apart;infer_instance

def ways (p : Pattern) (i : Slot) : ℕ := if i.val=0 ∨ mask p i ≠ 0 then 1 else 73
def volume (p : Pattern) := (List.ofFn (ways p)).prod
def group (L : List Pattern) := L.toFinset.biUnion family

theorem card (p : Pattern) : (family p).card = volume p := by
  rw [family,Fintype.card_piFinset,volume,List.prod_ofFn]
  apply prod_congr rfl
  intro i _
  unfold pick ways
  split <;> simp [Digit]

theorem separate {p q : Pattern} (h : Apart p q) : Disjoint (family p) (family q) := by
  obtain ⟨i,_,a,b,c⟩ := h
  exact disjoint_left.mpr fun _ s t => c ((access s i (.inr a)).symm.trans (access t i (.inr b)))

theorem count (L : List Pattern) (h : L.Pairwise Apart) :
    (group L).card = (L.map volume).sum := by
  induction L with
  | nil => simp [group]
  | cons p L ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    have u : Disjoint (family p) (group L) := by
      apply disjoint_left.mpr
      intro w h₁ h₂
      obtain ⟨q,g,e⟩ := mem_biUnion.mp h₂
      exact disjoint_left.mp (separate (a q (List.mem_toFinset.mp g))) h₁ e
    have j : group (p::L) = family p ∪ group L := by
      rw [group,List.toFinset_cons,biUnion_insert,group]
    rw [j,card_union_of_disjoint u,card,ih b,List.map_cons,List.sum_cons]

end Goldbach18.Masks61
#print axioms Goldbach18.Masks61.separate
#print axioms Goldbach18.Masks61.count
