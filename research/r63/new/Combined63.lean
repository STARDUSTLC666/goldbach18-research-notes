import Choice63
import OneNet63
import FastNet63
import MidNet63
/-! Exact filter volume and a lower bound on failure of the machine rules.
The R62 union of all simultaneous edits is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 3500
namespace Goldbach18.Graph63
open Cross49 Masks61 Four62 Finset

def filtered (oneNet fastNet midNet : Net) := Join63.selected (pack oneNet (Join63.mask .one))
  (pack fastNet (Join63.mask .fast)) (pack midNet (Join63.mask .mid))

variable (A B C : Net)

def Admits (A : Net) (s : Start) := ∀ {w : Word} {z : Fin 18},
  w ∈ space (plan s true true) → Valid (machine w) 14 z → Good A (w 12) (w 20) (w 22) (w 24)
def Volume (A : Net) (s : Start) (n : ℕ) :=
  let D := Join63.mask s
  cost A D.g D.k D.l D.m=n

open scoped Classical in
def Coverage : Prop :=
    (Four62.«universe».image machine).card=4174541427 ∧
    ((filtered A B C).image machine).card=42474105 ∧
    ((Four62.«universe» \ filtered A B C).image machine).card=4132067322 ∧
    ∀ M ∈ (Four62.«universe» \ filtered A B C).image machine, ∀ a z, ¬Spec M a 14 z

theorem collect (oa : Admits A .one) (fb : Admits B .fast) (mc : Admits C .mid)
    (x : Volume A .one 156078) (y : Volume B .fast 282604) (z : Volume C .mid 297095) :
    Coverage A B C := by
  have incl : filtered A B C ⊆ Four62.«universe» :=
    subset (pack A (Join63.mask .one)) (pack B (Join63.mask .fast)) (pack C (Join63.mask .mid))
  have n : (filtered A B C).card = 42474105 := by
    rw [filtered,Join63.exactCount,count A .one,count B .fast,count C .mid]
    exact congrArg₂ Nat.add (congrArg₂ Nat.add x (congrArg (73 * ·) y)) (congrArg (73 * ·) z)
  have needed {w : Word} {q : Fin 18} (h : w ∈ Four62.«universe»)
      (v : Valid (machine w) 14 q) : w ∈ filtered A B C := by
    simp only [filtered,Join63.selected,mem_union]
    rcases mem_union.mp h with e|e
    · rcases mem_union.mp e with t|t
      · exact Or.inl (Or.inl (belongs (s:=.one) (w:=w) (A:=A) t v (oa t v)))
      exact Or.inl (Or.inr (belongs (s:=.fast) (w:=w) (A:=B) t v (fb t v)))
    exact Or.inr (belongs (s:=.mid) (w:=w) (A:=C) e v (mc e v))
  classical
  refine ⟨(card_image_of_injective _ faithful).trans Four62.size,
    (card_image_of_injective _ faithful).trans n,?_,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset incl,Four62.size,n]
  intro M h a q v
  obtain ⟨w,m,rfl⟩ := mem_image.mp h
  obtain ⟨t,u⟩ := mem_sdiff.mp m
  exact u (needed t (valid v))

theorem mainResult : Coverage oneNet fastNet midNet :=
  collect oneNet fastNet midNet (@oneGood) (@fastGood) (@midGood) oneSize fastSize midSize

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.collect
#print axioms Goldbach18.Graph63.mainResult
