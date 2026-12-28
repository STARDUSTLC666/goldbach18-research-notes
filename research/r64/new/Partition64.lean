import Cases64
/-! The three branches are disjoint. Retaining G0 or K0 is exactly
the three-edit branch among hypothetical valid candidates. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 3000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

def trio (F : Family) := branch F .g ∪ branch F .k
def kept (F : Family) := trio F ∪ branch F .all

variable {w : Word} {z : Fin 18}

lemma apart (F : Family) {i j : Branch} (ne : i≠j) :
    Disjoint (branch F i) (branch F j) := by
  apply disjoint_left.mpr
  intro w p q
  have a := label F p
  have b := label F q
  cases i <;> cases j <;> first
    | exact ne rfl
    | exact a.1 b.1
    | exact a.2 b.2
    | exact b.1 a.1
    | exact b.2 a.2

theorem trioSize (F : Family) :
    (trio F).card = weightTotal F .g + weightTotal F .k := by
  rw [trio,card_union_of_disjoint (apart F (by decide)),branchSize,branchSize]

theorem keptSize (F : Family) :
    (kept F).card = weightTotal F .g + weightTotal F .k + weightTotal F .all := by
  have d : Disjoint (trio F) (branch F .all) :=
    disjoint_union_left.mpr ⟨apart F (by decide),apart F (by decide)⟩
  rw [kept,card_union_of_disjoint d,trioSize,branchSize]

theorem keptIn (F : Family) : kept F ⊆ Four62.«universe» :=
  union_subset (union_subset (branchIn F .g) (branchIn F .k)) (branchIn F .all)

theorem trioEq (F : Family) :
    trio F = (kept F).filter (fun v => v 12=59 ∨ v 20=64) := by
  ext w
  rw [mem_filter,kept,mem_union,trio,mem_union]
  constructor
  · intro h
    refine ⟨.inl h,?_⟩
    rcases h with h|h
    · exact .inl (label F h).1
    exact .inr (label F h).2
  rintro ⟨h|h,e⟩
  · exact h
  exact False.elim (e.elim (label F h).1 (label F h).2)

lemma different (h : w ∈ Four62.«universe») (v : Valid (machine w) 14 z) :
    (w 12,w 20)≠(59,64) := by
  rcases mem_union.mp h with e|e
  · rcases mem_union.mp e with g|g
    · exact (Join63.necessary (s:=.one) (w:=w) g v).2
    exact (Join63.necessary (s:=.fast) (w:=w) g v).2
  exact (Join63.necessary (s:=.mid) (w:=w) e v).2

theorem needTrio (F : Family) (t : ∀ s b, Fits s b (F s b))
    (h : w ∈ Four62.«universe») (v : Valid (machine w) 14 z) (u : w 12=59 ∨ w 20=64) :
    w ∈ trio F := by
  have d := different h v
  apply mem_union.mpr
  rcases u with e|e
  · exact .inl (needBranch F t h v (show InBranch .g w from
      ⟨e,fun a => d (Prod.ext e a)⟩))
  exact .inr (needBranch F t h v (show InBranch .k w from
      ⟨fun a => d (Prod.ext a e),e⟩))

theorem needKept (F : Family) (t : ∀ s b, Fits s b (F s b))
    (h : w ∈ Four62.«universe») (v : Valid (machine w) 14 z) : w ∈ kept F := by
  apply mem_union.mpr
  by_cases u : w 12=59 ∨ w 20=64
  · exact .inl (needTrio F t h v u)
  exact .inr (needBranch F t h v (show InBranch .all w from not_or.mp u))

end Goldbach18.Count64
#print axioms Goldbach18.Count64.apart
#print axioms Goldbach18.Count64.trioSize
#print axioms Goldbach18.Count64.keptSize
#print axioms Goldbach18.Count64.keptIn
#print axioms Goldbach18.Count64.trioEq
#print axioms Goldbach18.Count64.different
#print axioms Goldbach18.Count64.needTrio
#print axioms Goldbach18.Count64.needKept
