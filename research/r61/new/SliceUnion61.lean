import Slice61
/-! Removing duplicate settings at the unchanged table of each base. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
namespace Goldbach18.Masks61
open Finset

def pool (s : Start) := space (plan s true false) ∪ space (plan s false true)
def search := pool .one ∪ pool .fast ∪ pool .mid

lemma fixed {s : Start} {w : Word} (h : w ∈ pool s)
    (i : Slot) (hi : i.val=2 ∨ i.val=11) : w i = digit (template s) i := by
  have hold (g l : Bool) (m : w ∈ space (plan s g l)) : w i = digit (template s) i := by
    have x := Fintype.mem_piFinset.mp m i
    have b : plan s g l i = some (digit (template s) i) := by
      unfold plan
      rw [ite_eq_right (by omega)]
    simpa only [options,b,mem_singleton] using x
  rcases mem_union.mp h with x|x <;> exact hold _ _ x

lemma sep {s t : Start} (ne : s ≠ t) : Disjoint (pool s) (pool t) := by
  apply disjoint_left.mpr
  intro w h j
  have b := (fixed h 2 (.inl rfl)).symm.trans (fixed j 2 (.inl rfl))
  have f := (fixed h 11 (.inr rfl)).symm.trans (fixed j 11 (.inr rfl))
  cases s <;> cases t <;> first
    | exact ne rfl
    | exact (show ¬ _ from by decide +kernel) b
    | exact (show ¬ _ from by decide +kernel) f

theorem triple (S : Finset Word) :
    (S ∩ search).card = (S ∩ pool .one).card + (S ∩ pool .fast).card +
      (S ∩ pool .mid).card := by
  have d (s t) (n : s ≠ t) : Disjoint (S ∩ pool s) (S ∩ pool t) :=
    (sep n).mono inter_subset_right inter_subset_right
  rw [search,inter_union_distrib_left,inter_union_distrib_left,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨d .one .mid (by decide),d .fast .mid (by decide)⟩),
    card_union_of_disjoint (d .one .fast (by decide))]

theorem addBack (s : Start) (S : Finset Word) :
    (S ∩ pool s).card + (S ∩ space (plan s false false)).card =
      (S ∩ space (plan s true false)).card + (S ∩ space (plan s false true)).card := by
  rw [pool,inter_union_distrib_left,← coincide]
  have u : ∀ a b : Finset Word, S ∩ (a ∩ b) = (S ∩ a) ∩ (S ∩ b) := by
    intro a b
    ext w
    simp only [mem_inter]
    tauto
  rw [u]
  apply card_union_add_card_inter

def capacity (t : Plan) :=
  (List.ofFn (fun i : Slot => if (t i).isSome then 1 else 73 : Slot → ℕ)).prod

theorem poolCard (t : Plan) : (space t).card=capacity t := by
  rw [space,Fintype.card_piFinset,capacity,List.prod_ofFn]
  apply prod_congr rfl
  intro i _
  unfold options
  cases t i <;> simp [Digit]

theorem denominator : search.card = 1566579 := by
  have size (s : Start) : (pool s).card =
      capacity (plan s true false)+capacity (plan s false true)-capacity (plan s false false) := by
    have y := addBack s univ
    simp only [univ_inter,poolCard] at y
    omega
  have x := triple univ
  simp only [univ_inter,size] at x
  exact x.trans (by decide +kernel)
end Goldbach18.Masks61
#print axioms Goldbach18.Masks61.triple
#print axioms Goldbach18.Masks61.addBack
#print axioms Goldbach18.Masks61.denominator
