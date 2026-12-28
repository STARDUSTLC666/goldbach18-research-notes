import DropCheck64
/-! Lift the six disjoint, duplicate-free lists to machine tables,
including every choice of the instruction R0. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

def dropSlice (D : Tripdrop) (b : Branch) :=
  Join63.selected (D .one b).toFinset (D .fast b).toFinset (D .mid b).toFinset

def dropped (D : Tripdrop) := dropSlice D .g ∪ dropSlice D .k

def dropWeight (N : Lengths) (b : Branch) := N .one b + 73 * N .fast b + 73 * N .mid b
def dropTotal (N : Lengths) := dropWeight N .g + dropWeight N .k

def trimmed (F : Family) (D : Tripdrop) := trio F \ dropped D
def remaining (F : Family) (D : Tripdrop) := trimmed F D ∪ branch F .all

variable {F : Family} {D : Tripdrop} {N : Lengths} {b : Branch} {w : Word} {z : Fin 18}

theorem CheckedDrops.sliceSub (t : CheckedDrops F D N) (hb : b≠.all) :
    dropSlice D b ⊆ branch F b :=
  union_subset_union (union_subset_union (t .one b hb).accepted (t .fast b hb).accepted)
    (t .mid b hb).accepted

theorem CheckedDrops.sub (t : CheckedDrops F D N) : dropped D ⊆ trio F :=
  union_subset_union (t.sliceSub (b:=.g) (by decide)) (t.sliceSub (b:=.k) (by decide))

theorem CheckedDrops.sliceSize (t : CheckedDrops F D N) (hb : b≠.all) :
    (dropSlice D b).card=dropWeight N b :=
  (Join63.exactCount (D .one b).toFinset (D .fast b).toFinset (D .mid b).toFinset).trans
    (congrArg₂ Nat.add (congrArg₂ Nat.add (t .one b hb).count
      (congrArg (73 * ·) (t .fast b hb).count)) (congrArg (73 * ·) (t .mid b hb).count))

theorem CheckedDrops.size (t : CheckedDrops F D N) : (dropped D).card=dropTotal N := by
  have d : Disjoint (dropSlice D .g) (dropSlice D .k) :=
    (apart F (i:=.g) (j:=.k) (by decide)).mono (t.sliceSub (by decide)) (t.sliceSub (by decide))
  exact (card_union_of_disjoint d).trans
    (congrArg₂ Nat.add (t.sliceSize (b:=.g) (by decide)) (t.sliceSize (b:=.k) (by decide)))

theorem SafeDrops.avoid (r : SafeDrops D) (v : Valid (machine w) 14 z) : w ∉ dropped D := by
  have aux {i : Branch} (hb : i≠.all) : w ∉ dropSlice D i := by
    simp only [dropSlice,Join63.selected,mem_union]
    rintro ((p|p)|p)
    · exact NoHit.absent (s:=.one) (L:=D .one i) (r .one i hb) v p
    · exact NoHit.absent (s:=.fast) (L:=D .fast i) (r .fast i hb) v p
    exact NoHit.absent (s:=.mid) (L:=D .mid i) (r .mid i hb) v p
  exact fun p => (mem_union.mp p).elim (aux (i:=.g) (by decide)) (aux (i:=.k) (by decide))

theorem noOverlap (F : Family) : Disjoint (trio F) (branch F .all) :=
  disjoint_union_left.mpr ⟨apart F (by decide),apart F (by decide)⟩

theorem remainingSub (F : Family) (D : Tripdrop) : remaining F D ⊆ kept F :=
  union_subset_union sdiff_subset (Subset.refl _)

theorem CheckedDrops.difference (t : CheckedDrops F D N) :
    remaining F D = kept F \ dropped D := by
  have d : Disjoint (branch F .all) (dropped D) :=
    (noOverlap F).symm.mono_right t.sub
  rw [remaining,trimmed,kept,union_sdiff_distrib,sdiff_eq_self_of_disjoint d]

theorem trimEq (F : Family) (D : Tripdrop) :
    trimmed F D = (remaining F D).filter (fun v => v 12=59 ∨ v 20=64) := by
  ext w
  rw [mem_filter,remaining,mem_union]
  constructor
  · intro p
    refine ⟨.inl p,?_⟩
    have q : w ∈ trio F := (mem_sdiff.mp p).1
    rw [trioEq] at q
    exact (mem_filter.mp q).2
  rintro ⟨h|h,e⟩
  · exact h
  exact False.elim (e.elim (label F h).1 (label F h).2)

end Goldbach18.Count64
#print axioms Goldbach18.Count64.CheckedDrops.sliceSub
#print axioms Goldbach18.Count64.CheckedDrops.sub
#print axioms Goldbach18.Count64.CheckedDrops.sliceSize
#print axioms Goldbach18.Count64.CheckedDrops.size
#print axioms Goldbach18.Count64.SafeDrops.avoid
#print axioms Goldbach18.Count64.noOverlap
#print axioms Goldbach18.Count64.remainingSub
#print axioms Goldbach18.Count64.CheckedDrops.difference
#print axioms Goldbach18.Count64.trimEq
