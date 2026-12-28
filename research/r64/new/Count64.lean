import Partition64
/-! Transfer the disjoint filter counts to actual machine tables. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

theorem weighted (F : Family) (b : Branch) {x y z : ℕ}
    (a : volume .one b (F .one b)=x) (c : volume .fast b (F .fast b)=y)
    (d : volume .mid b (F .mid b)=z) : weightTotal F b = x + 73 * y + 73 * z :=
  congrArg₂ Nat.add (congrArg₂ Nat.add a (congrArg (73 * ·) c)) (congrArg (73 * ·) d)

/-- Every survivor, even without a behavioral hypothesis, changes both L0 and M0. -/
theorem changedLM (F : Family) {w : Word} (h : w ∈ kept F) :
    w 22≠56 ∧ w 24≠56 := by
  have aux {s : Start} (p : Pass (Join63.mask s) w) : w 22≠56 ∧ w 24≠56 := by
    apply Four62.lm p
    cases s <;> decide +kernel
  have localAux {b : Branch} (u : w ∈ branch F b) : w 22≠56 ∧ w 24≠56 := by
    simp only [branch,Join63.selected,mem_union,member] at u
    rcases u with (x|x)|x
    · exact aux (s:=.one) x.2.1
    · exact aux (s:=.fast) x.2.1
    exact aux (s:=.mid) x.2.1
  simp only [kept,trio,mem_union] at h
  rcases h with (x|x)|x <;> exact localAux x

open scoped Classical in
def Report (F : Family) (n m : ℕ) : Prop :=
  (trio F).card=n ∧ (branch F .all).card=m ∧ (kept F).card=n+m ∧
  (Four62.«universe».image machine).card=4174541427 ∧
  ((trio F).image machine).card=n ∧ ((branch F .all).image machine).card=m ∧
  ((kept F).image machine).card=n+m ∧
  ((Four62.«universe» \ kept F).image machine).card=4174541427-(n+m) ∧
  (∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
      w 12=59 ∨ w 20=64 → w ∈ trio F) ∧
  (∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
      w ∈ kept F) ∧
  ∀ M ∈ (Four62.«universe» \ kept F).image machine, ∀ a z, ¬Spec M a 14 z

theorem finish (F : Family) (n m : ℕ) (t : ∀ s b, Fits s b (F s b))
    (x : weightTotal F .g + weightTotal F .k=n) (y : weightTotal F .all=m) :
    Report F n m := by
  classical
  have tr := (trioSize F).trans x
  have al := (branchSize F .all).trans y
  have ke : (kept F).card = n+m := (keptSize F).trans (congrArg₂ Nat.add x y)
  refine ⟨tr,al,ke,(card_image_of_injective _ faithful).trans Four62.size,
    (card_image_of_injective _ faithful).trans tr,(card_image_of_injective _ faithful).trans al,
    (card_image_of_injective _ faithful).trans ke,?_,fun {_} {_} => needTrio F t,
    fun {_} {_} => needKept F t,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset (keptIn F),Four62.size,ke]
  intro M h a q v
  obtain ⟨w,g,rfl⟩ := mem_image.mp h
  obtain ⟨s,r⟩ := mem_sdiff.mp g
  exact r (needKept F t s (valid v))

end Goldbach18.Count64
#print axioms Goldbach18.Count64.weighted
#print axioms Goldbach18.Count64.changedLM
#print axioms Goldbach18.Count64.finish
