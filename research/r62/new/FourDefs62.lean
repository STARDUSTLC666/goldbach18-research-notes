import Check62
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Goldbach18.Four62
open Finset Patch60 Masks61 Change62

def «universe» := space (plan .one true true) ∪ space (plan .fast true true) ∪
  space (plan .mid true true)

structure Allow where
  g : List Digit
  k : List Digit
  l : List Digit
  m : List Digit

def Pass (B : Allow) (w : Word) :=
  w 12 ∈ B.g ∧ w 20 ∈ B.k ∧ w 22 ∈ B.l ∧ w 24 ∈ B.m

def vol (B : Allow) := B.g.length * B.k.length * B.l.length * B.m.length

lemma fixedSlot {s : Start} {w : Word} (h : w ∈ space (plan s true true))
    (i : Slot) (hi : i.val=2 ∨ i.val=11) : w i = digit (template s) i := by
  apply forced h
  unfold plan
  rw [ite_eq_right (by omega)]

lemma apart {s t : Start} (ne : s ≠ t) :
    Disjoint (space (plan s true true)) (space (plan t true true)) := by
  apply disjoint_left.mpr
  intro w h j
  have b := (fixedSlot h 2 (.inl rfl)).symm.trans (fixedSlot j 2 (.inl rfl))
  have f := (fixedSlot h 11 (.inr rfl)).symm.trans (fixedSlot j 11 (.inr rfl))
  cases s <;> cases t <;> first
    | exact ne rfl
    | exact (show ¬ _ from by decide +kernel) b
    | exact (show ¬ _ from by decide +kernel) f

theorem size : «universe».card = 4174541427 := by
  rw [«universe»,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨apart (by decide),apart (by decide)⟩),card_union_of_disjoint (apart (by decide)),
    poolCard,poolCard,poolCard]
  decide +kernel

end Goldbach18.Four62
#print axioms Goldbach18.Four62.apart
#print axioms Goldbach18.Four62.size
