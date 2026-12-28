import Combined63
import Three63
/-! Count the branch retaining G0 or K0, and prove it covers every
valid candidate with exactly three changes among the four switches. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
namespace Goldbach18.Graph63
open Masks61 Four62 Cross49 Finset

def shortlist (A B C : Net) := Join63.selected (smaller A (Join63.mask .one))
    (smaller B (Join63.mask .fast)) (smaller C (Join63.mask .mid))

lemma splits (A B C : Net) :
    shortlist A B C = (filtered A B C).filter (fun w => w 12=59 ∨ w 20=64) := by
  have link (s : Start) (T : Finset Quad) :
      Join63.accepted s (T.filter fixedOne) =
        (Join63.accepted s T).filter (fun w => w 12=59 ∨ w 20=64) := by
    ext w
    simp only [Join63.accepted,mem_filter,and_assoc]
    rfl
  unfold shortlist filtered Join63.selected smaller
  rw [filter_union,filter_union,link,link,link]

def partialSize (A : Net) (s : Start) :=
  let D := Join63.mask s
  cost A [59] D.k D.l D.m + cost A D.g [64] D.l D.m

def Sharp (A B C : Net) : Prop :=
  (shortlist A B C).card=973875 ∧
    (filtered A B C \ shortlist A B C).card=41500230 ∧
    ∀ {s : Start} {w : Word} {z : Fin 18}, w ∈ space (plan s true true) →
      Valid (machine w) 14 z → w 12=59 ∨ w 20=64 →
        w ∈ shortlist A B C ∧ w 22≠56 ∧ w 24≠56 ∧
        ((w 12=59 ∧ w 20≠64) ∨ (w 20=64 ∧ w 12≠59))

theorem localCount (A B C : Net) (cover : Coverage A B C)
    (oa : Admits A .one) (fb : Admits B .fast) (mc : Admits C .mid)
    (d : (A.gk 59).testBit 64=false ∧ (B.gk 59).testBit 64=false ∧
      (C.gk 59).testBit 64=false) (x : partialSize A .one=4362)
    (y : partialSize B .fast=6531) (z : partialSize C .mid=6750) : Sharp A B C := by
  classical
  have n : (shortlist A B C).card=973875 := by
    rw [shortlist,Join63.exactCount,smallerSize A .one d.1,smallerSize B .fast d.2.1,
      smallerSize C .mid d.2.2]
    exact congrArg₂ Nat.add (congrArg₂ Nat.add x (congrArg (73 * ·) y)) (congrArg (73 * ·) z)
  refine ⟨n,?_,?_⟩
  · have sub : shortlist A B C ⊆ filtered A B C := by rw [splits];exact filter_subset _ _
    have total : (filtered A B C).card=42474105 :=
      (card_image_of_injective _ faithful).symm.trans cover.2.1
    rw [card_sdiff_of_subset sub,total,n]
  intro s w q h v u
  have b : w ∈ filtered A B C := by
    simp only [filtered,Join63.selected,mem_union]
    cases s with
    | one => exact Or.inl (Or.inl (belongs (s:=.one) (w:=w) (A:=A) h v (oa h v)))
    | fast => exact Or.inl (Or.inr (belongs (s:=.fast) (w:=w) (A:=B) h v (fb h v)))
    | mid => exact Or.inr (belongs (s:=.mid) (w:=w) (A:=C) h v (mc h v))
  obtain ⟨l,m,r⟩ := Four62.three (w:=w) (s:=s) h v
  rw [splits]
  refine ⟨mem_filter.mpr ⟨b,u⟩,l,m,?_⟩
  rcases u with f|f
  · exact .inl ⟨f,r.resolve_left (not_not.mpr f)⟩
  exact .inr ⟨f,r.resolve_right (not_not.mpr f)⟩

theorem narrowResult : Sharp oneNet fastNet midNet :=
  localCount oneNet fastNet midNet mainResult (@oneGood) (@fastGood) (@midGood)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.splits
#print axioms Goldbach18.Graph63.localCount
#print axioms Goldbach18.Graph63.narrowResult
