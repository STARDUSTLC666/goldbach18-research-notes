import Terminal66
import FastPair66
import MidPair66
/-! Count a necessary filter after eliminating the Single template. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
namespace Goldbach18.Sets66
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Finset

def remaining (F T : Net) :=
  Join63.selected ∅ (part .fast .all F) (part .mid .all T)

theorem remainingSize (F T : Net) :
    (remaining F T).card=73*volume .fast .all F+73*volume .mid .all T := by
  rw [remaining, Join63.exactCount,card_empty,zero_add,Count64.partSize,Count64.partSize]

theorem need {F T : Net} (f : Fits .fast .all F) (t : Fits .mid .all T)
    {w : Word} {z : Fin 18} (h : w ∈ Four62.«universe») (v : Valid (machine w) 14 z) :
    w ∈ remaining F T := by
  obtain ⟨g,k,_⟩ := Tree65.requireAll h v
  have q : InBranch .all w := ⟨g,k⟩
  rcases mem_union.mp h with x|x
  · rcases mem_union.mp x with y|y
    · exact False.elim (noOne (w:=w) y v)
    exact mem_union.mpr (.inl (mem_union.mpr (.inr
      (localFit (s:=.fast) (b:=.all) (A:=F) (w:=w) f y v q))))
  exact mem_union.mpr (.inr (localFit (s:=.mid) (b:=.all) (A:=T) (w:=w) t x v q))

open scoped Classical in
structure Report (X : Finset Word) (n m : ℕ) : Prop where
  necessary : ∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z → w ∈ X
  total : (X.image machine).card = n
  removed : ((Four62.«universe» \ X).image machine).card = m
  bad : ∀ M ∈ (Four62.«universe» \ X).image machine, ∀ a z, ¬Spec M a 14 z

theorem combine {F T : Net} {n m : ℕ} (f : Fits .fast .all F) (t : Fits .mid .all T)
    (a : volume .fast .all F=n) (b : volume .mid .all T=m) :
    Report (remaining F T) (73*n+73*m) (4174541427-(73*n+73*m)) := by
  classical
  have sub : remaining F T ⊆ Four62.«universe» :=
    Graph63.subset ∅ (part .fast .all F) (part .mid .all T)
  have size : (remaining F T).card=73*n+73*m := by rw [remainingSize,a,b]
  refine ⟨fun h v => need f t h v,?_,?_,?_⟩
  · rw [card_image_of_injective _ faithful,size]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sub,Four62.size,size]
  intro M q a' z v
  obtain ⟨w,x,rfl⟩ := mem_image.mp q
  obtain ⟨h,u⟩ := mem_sdiff.mp x
  exact u (need f t h (valid v))

def filter66 := remaining fastPairNet midPairNet

theorem result : Report filter66 14098271 4160443156 :=
  combine fastPairFits midPairFits fastPairSize midPairSize

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.remainingSize
#print axioms Goldbach18.Sets66.need
#print axioms Goldbach18.Sets66.combine
#print axioms Goldbach18.Sets66.result
