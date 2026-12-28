import RowDefs65
/-! Expand set bits into distinct packed assignments (R0, quadruple).
The size of the realized machine slice is exactly the population count. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3500
namespace Goldbach18.Rows65
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Finset

def choices (u : Quad × ℕ) : List (Digit × Quad) :=
  ((List.finRange 73).filter fun r => u.2.testBit r.val).map fun r => (r,u.1)

def expand (R : Rows) := R.flatMap choices

theorem mem_choices {u : Quad × ℕ} {r : Digit} {q : Quad} :
    (r,q) ∈ choices u ↔ q=u.1 ∧ u.2.testBit r.val=true := by
  constructor
  · intro h
    obtain ⟨t,hf,e⟩ := List.mem_map.mp h
    have g := (List.mem_filter.mp hf).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨rfl,g⟩
  rintro ⟨rfl,p⟩
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨List.mem_finRange _,p⟩,rfl⟩

theorem expand_length (R : Rows) : (expand R).length=tally R := by
  simp only [expand,List.length_flatMap,choices,List.length_map,bits_eq,tally]

theorem expand_nodup {R : Rows} (t : (keys R).Nodup) : (expand R).Nodup := by
  have p : R.Pairwise (fun a b => a.1≠b.1) := List.pairwise_map.mp t
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro u _
    exact ((List.nodup_finRange 73).filter _).map (fun _ _ e => (Prod.mk.inj e).1)
  exact p.imp fun {_u _v} ne ⟨r,q⟩ a b =>
    ne ((mem_choices.mp a).1.symm.trans (mem_choices.mp b).1)

def realized (s : Start) (R : Rows) :=
  (space (plan s true true)).filter (fun w => Join63.packed w ∈ (expand R).toFinset)

variable {s : Start} {R : Rows} {w : Word} {z : Fin 18} {n m : ℕ}

theorem entry : w ∈ realized s R ↔ w ∈ space (plan s true true) ∧
    ∃ u ∈ R, Join63.proj w=u.1 ∧ u.2.testBit (w 34).val=true := by
  simp only [realized,mem_filter,List.mem_toFinset,expand,List.mem_flatMap,Join63.packed,
    mem_choices]

theorem realizedSub (s : Start) (R : Rows) : realized s R ⊆ full s R := by
  intro w h
  obtain ⟨p,u,q,e,_⟩ := entry.mp h
  exact mem_filter.mpr ⟨p,List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,q,e.symm⟩)⟩

theorem Guards.need (r : Guards s R) (h : w ∈ full s R) (v : Valid (machine w) 14 z) :
    w ∈ realized s R := by
  obtain ⟨t,q⟩ := mem_filter.mp h
  obtain ⟨u,p,e⟩ := List.mem_map.mp (List.mem_toFinset.mp q)
  exact entry.mpr ⟨t,u,p,e.symm,r t v u p e.symm⟩

theorem realize_image (a : s≠.one) (R : Rows) :
    (realized s R).image Join63.packed=(expand R).toFinset := by
  ext u
  constructor
  · intro h
    obtain ⟨w,p,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp p).2
  intro h
  obtain ⟨r,q⟩ := u
  have hr : r ∈ options (plan s true true) 34 := by simp [options,plan,a]
  have p := Join63.realize (s:=s) hr q
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨p,h⟩,Join63.repack s r q⟩

theorem RowCheck.size (t : RowCheck s R n m) (a : s≠.one) : (realized s R).card=m := by
  have e := congrArg Finset.card (realize_image a R)
  rw [List.toFinset_card_of_nodup (expand_nodup t.fresh),expand_length,t.2.1,
    card_image_of_injOn] at e
  · exact e
  intro w hw v hv g
  apply Four62.inject (s:=s) (mem_filter.mp hw).1 (mem_filter.mp hv).1
  exact congrArg (fun u : Digit × Quad =>
    (u.1,(((u.2.1,u.2.2.1),u.2.2.2.1),u.2.2.2.2))) g

end Goldbach18.Rows65
#print axioms Goldbach18.Rows65.mem_choices
#print axioms Goldbach18.Rows65.expand_length
#print axioms Goldbach18.Rows65.expand_nodup
#print axioms Goldbach18.Rows65.entry
#print axioms Goldbach18.Rows65.realizedSub
#print axioms Goldbach18.Rows65.Guards.need
#print axioms Goldbach18.Rows65.realize_image
#print axioms Goldbach18.Rows65.RowCheck.size
