import RowDefs65
/-! The two lists, ignoring their masks, account for every member
of the exact R64 three-change filter. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
namespace Goldbach18.Rows65
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Finset

variable {s : Start} {R : Rows} {n m : ℕ} {w : Word}

theorem selected_iff (U : Start → Finset Quad) (p : w ∈ space (plan s true true)) :
    w ∈ Join63.selected (U .one) (U .fast) (U .mid) ↔ Join63.proj w ∈ U s := by
  have extract {t : Start} (h : w ∈ Join63.accepted t (U t)) :
      Join63.proj w ∈ U s := by
    obtain ⟨q,r⟩ := mem_filter.mp h
    have e : s=t := by
      by_contra ne
      exact disjoint_left.mp (Four62.apart ne) p q
    exact e.symm ▸ r
  simp only [Join63.selected,mem_union]
  constructor
  · rintro ((h|h)|h)
    · exact extract (t:=.one) h
    · exact extract (t:=.fast) h
    exact extract (t:=.mid) h
  intro h
  have q : w ∈ Join63.accepted s (U s) := mem_filter.mpr ⟨p,h⟩
  cases s
  · exact .inl (.inl q)
  · exact .inl (.inr q)
  exact .inr q

theorem to_part {b : Branch} {q : Quad}
    (h : hit (nets s b) (Count64.pool s b) q=true) : q ∈ part s b (nets s b) := by
  obtain ⟨g,k,l,m⟩ := q
  exact List.mem_toFinset.mpr (contains (nets s b) _ _ _ _ (of_decide_eq_true h))

theorem RowCheck.sub (a : RowCheck s R n m) : full s R ⊆ trimmed nets drops := by
  intro w h
  obtain ⟨p,v⟩ := mem_filter.mp h
  have t : Join63.proj w ∈ keys R := List.mem_toFinset.mp v
  have good (b : Branch) := selected_iff (fun i => part i b (nets i b)) p
  have miss (b : Branch) := selected_iff (fun i => (drops i b).toFinset) p
  refine mem_sdiff.mpr ⟨mem_union.mpr ?_,?_⟩
  · have ok := List.all_eq_true.mp a.2.2.2.1 _ t
    rcases Bool.or_eq_true_iff.mp ok with g|k
    · exact .inl ((good .g).mpr (to_part (s:=s) (b:=.g) g))
    exact .inr ((good .k).mpr (to_part (s:=s) (b:=.k) k))
  intro bad
  rcases mem_union.mp bad with g|k
  · exact separated a.2.2.2.2.1 t (List.mem_toFinset.mp ((miss .g).mp g))
  exact separated a.2.2.2.2.2 t (List.mem_toFinset.mp ((miss .k).mp k))

theorem fullSub (s : Start) (R : Rows) : full s R ⊆ space (plan s true true) :=
  filter_subset _ _

theorem cover {A B : Rows} {i j x y : ℕ}
    (a : RowCheck .fast A i x) (b : RowCheck .mid B j y) (eq : 73*i + 73*j=93367) :
    both A B = trimmed nets drops := by
  have d : Disjoint (full .fast A) (full .mid B) :=
    (Four62.apart (s:=.fast) (t:=.mid) (by decide)).mono (fullSub _ _) (fullSub _ _)
  refine eq_of_subset_of_card_le (union_subset a.sub b.sub) ?_
  have h : (both A B).card=93367 := by
    rw [both,card_union_of_disjoint d,a.fullSize,b.fullSize]
    exact eq
  exact (Cuts64.result.threeSize.trans h.symm).le

end Goldbach18.Rows65
#print axioms Goldbach18.Rows65.selected_iff
#print axioms Goldbach18.Rows65.to_part
#print axioms Goldbach18.Rows65.RowCheck.sub
#print axioms Goldbach18.Rows65.fullSub
#print axioms Goldbach18.Rows65.cover
