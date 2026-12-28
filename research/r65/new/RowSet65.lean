import Cover65
import Lift65
/-! Combine two free R0 slices and keep the unchanged R64 four-change branch. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
namespace Goldbach18.Rows65
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Finset

def survivors (A B : Rows) := realized .fast A ∪ realized .mid B
def combined (A B : Rows) := survivors A B ∪ branch nets .all

variable {A B : Rows} {i j x y : ℕ} {w : Word} {z : Fin 18}

theorem threeSize (a : RowCheck .fast A i x) (b : RowCheck .mid B j y) :
    (survivors A B).card=x+y := by
  have d : Disjoint (realized .fast A) (realized .mid B) :=
    (Four62.apart (s:=.fast) (t:=.mid) (by decide)).mono (filter_subset _ _) (filter_subset _ _)
  rw [survivors,card_union_of_disjoint d,a.size (by decide),b.size (by decide)]

theorem threeSub (c : both A B = trimmed nets drops) : survivors A B ⊆ trimmed nets drops := by
  rw [←c]
  exact union_subset_union (realizedSub .fast A) (realizedSub .mid B)

theorem needThree (c : both A B = trimmed nets drops) (u : Guards .fast A) (v : Guards .mid B)
    (t : w ∈ trimmed nets drops) (p : Valid (machine w) 14 z) : w ∈ survivors A B := by
  rw [←c] at t
  rcases mem_union.mp t with f|g
  · exact mem_union.mpr (.inl (Guards.need (s:=.fast) (R:=A) u f p))
  exact mem_union.mpr (.inr (Guards.need (s:=.mid) (R:=B) v g p))

theorem combinedSub (c : both A B = trimmed nets drops) :
    combined A B ⊆ remaining nets drops :=
  union_subset_union (threeSub c) (Subset.refl _)

theorem combinedSize (c : both A B = trimmed nets drops) (e : (survivors A B).card=x) :
    (combined A B).card=x+17404203 := by
  have d : Disjoint (survivors A B) (branch nets .all) :=
    (noOverlap nets).mono_left ((threeSub c).trans sdiff_subset)
  rw [combined,card_union_of_disjoint d,e,Cuts64.result.fourSize]

theorem needAll (c : both A B = trimmed nets drops) (u : Guards .fast A) (v : Guards .mid B)
    (t : w ∈ Four62.«universe») (p : Valid (machine w) 14 z) : w ∈ combined A B := by
  rcases mem_union.mp (Cuts64.result.need t p) with g|h
  · exact mem_union.mpr (.inl (needThree c u v g p))
  exact mem_union.mpr (.inr h)

theorem splitEq (c : both A B = trimmed nets drops) :
    survivors A B = (combined A B).filter (fun w => w 12=59 ∨ w 20=64) := by
  ext w
  rw [mem_filter,combined,mem_union]
  constructor
  · intro h
    have g := threeSub c h
    rw [trimEq] at g
    exact ⟨.inl h,(mem_filter.mp g).2⟩
  rintro ⟨h|h,e⟩
  · exact h
  exact False.elim (e.elim (label nets h).1 (label nets h).2)

end Goldbach18.Rows65
#print axioms Goldbach18.Rows65.threeSize
#print axioms Goldbach18.Rows65.threeSub
#print axioms Goldbach18.Rows65.needThree
#print axioms Goldbach18.Rows65.combinedSub
#print axioms Goldbach18.Rows65.combinedSize
#print axioms Goldbach18.Rows65.needAll
#print axioms Goldbach18.Rows65.splitEq
