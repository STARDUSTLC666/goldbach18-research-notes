import Hits67
/-! Count only distinct removals that were still in the R66 filter. -/
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 11000
namespace Goldbach18.Hits67
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Rows65 Finset

theorem allBits {R : Rows} {s : Start} {w : Word} {z : Fin 18}
    (ok : Rejects s R) (a : R.all (fun x => x.2 == RMask64.full)=true)
    (h : w ∈ space (plan s true true)) (u : Join63.proj w ∈ keys R) :
    ¬Valid (machine w) 14 z := by
  obtain ⟨r,t,e⟩ := List.mem_map.mp u
  have b : r.2=RMask64.full := eq_of_beq (List.all_eq_true.mp a r t)
  exact ok h ⟨r,t,e.symm,by rw [b];exact RMask64.whole (w 34)⟩

variable {A B : Rows} {F T : Net} {i j x y : ℕ}

theorem deduct (p : DropCheck .fast .all F (keys A) i)
    (q : DropCheck .mid .all T (keys B) j) (m : tally A=x) (n : tally B=y) :
    survivors A B ⊆ Sets66.remaining F T ∧ (survivors A B).card=x+y := by
  constructor
  · exact union_subset_union ((inside p).trans subset_union_right) (inside q)
  have d : Disjoint (realized .fast A) (realized .mid B) :=
    (Four62.apart (s:=.fast) (t:=.mid) (by decide)).mono (filter_subset _ _) (filter_subset _ _)
  exact (card_union_of_disjoint d).trans (congrArg₂ Nat.add
    (Hits67.size (s:=.fast) (by decide) p.distinct m)
    (Hits67.size (s:=.mid) (by decide) q.distinct n))

theorem subtract (a : Rejects .fast A) (b : Rejects .mid B)
    (r : Sets66.Report (Sets66.remaining F T) 14098271 4160443156)
    (h : survivors A B ⊆ Sets66.remaining F T ∧ (survivors A B).card=4572) :
    Sets66.Report (Sets66.remaining F T \ survivors A B) 14093699 4160447728 := by
  classical
  have sub : Sets66.remaining F T ⊆ Four62.«universe» :=
    Graph63.subset ∅ (part .fast .all F) (part .mid .all T)
  have need {w : Word} {z : Fin 18} (u : w ∈ Four62.«universe») (v : Valid (machine w) 14 z) :
      w ∈ Sets66.remaining F T \ survivors A B := by
    refine mem_sdiff.mpr ⟨r.necessary u v,?_⟩
    intro e
    rcases (show w ∈ realized .fast A ∨ w ∈ realized .mid B from mem_union.mp e) with t|t
    · exact Hits67.reject (s:=.fast) (R:=A) (w:=w) (z:=z) a t v
    exact Hits67.reject (s:=.mid) (R:=B) (w:=w) (z:=z) b t v
  have count : (Sets66.remaining F T \ survivors A B).card=14093699 := by
    have t := r.total
    rw [card_image_of_injective _ faithful] at t
    rw [card_sdiff_of_subset h.1,t,h.2]
  refine ⟨@need,?_,?_,?_⟩
  · rw [card_image_of_injective _ faithful,count]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset (sdiff_subset.trans sub),
      Four62.size,count]
  intro M c a' z v
  obtain ⟨w,f,rfl⟩ := mem_image.mp c
  obtain ⟨u,e⟩ := mem_sdiff.mp f
  exact e (need u (valid v))

end Goldbach18.Hits67
#print axioms Goldbach18.Hits67.allBits
#print axioms Goldbach18.Hits67.deduct
#print axioms Goldbach18.Hits67.subtract
