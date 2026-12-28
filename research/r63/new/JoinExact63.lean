import Join63
/-! The bound on a set defined by the quadruple tests alone is attained.
This asserts no behavioral property of any surviving machine. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
namespace Goldbach18.Join63
open Finset Cross49 Masks61 Four62

def inflate (s : Start) (r : Digit) (u : Quad) : Word := fun i =>
  if i.val=34 then r else if i.val=12 then u.1 else if i.val=20 then u.2.1
  else if i.val=22 then u.2.2.1 else if i.val=24 then u.2.2.2 else digit (template s) i

lemma repack (s : Start) (r : Digit) (u : Quad) : packed (inflate s r u)=(r,u) := by
  rfl

lemma realize {s : Start} {r : Digit} (hr : r ∈ options (plan s true true) 34) (u : Quad) :
    inflate s r u ∈ space (plan s true true) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases a : i.val=34
  · have e : i=34 := Fin.ext a
    subst i
    exact hr
  by_cases b : i.val=12
  · simp [options,plan,b]
  by_cases c : i.val=20
  · simp [options,plan,c]
  by_cases d : i.val=22
  · simp [options,plan,d]
  by_cases f : i.val=24
  · simp [options,plan,f]
  simp [options,plan,inflate,a,b,c,d,f]

def accepted (s : Start) (U : Finset Quad) :=
  (space (plan s true true)).filter (fun w => proj w ∈ U)

theorem image_eq (s : Start) (U : Finset Quad) :
    (accepted s U).image packed=options (plan s true true) 34 ×ˢ U := by
  ext v
  obtain ⟨r,u⟩ := v
  constructor
  · intro h
    obtain ⟨w,t,e⟩ := mem_image.mp h
    obtain ⟨a,b⟩ := mem_filter.mp t
    rw [←e]
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp a 34,b⟩
  intro h
  obtain ⟨hr,hu⟩ := mem_product.mp h
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨realize (s:=s) hr u,hu⟩,repack s r u⟩

theorem exactSlice (s : Start) (U : Finset Quad) :
    (accepted s U).card=weight s * U.card := by
  have eq := congrArg Finset.card (image_eq s U)
  rw [card_product,weight_eq,card_image_of_injOn] at eq
  · exact eq
  intro w hw v hv g
  apply Four62.inject (s:=s) (mem_filter.mp hw).1 (mem_filter.mp hv).1
  exact congrArg (fun u : Digit × Quad =>
    (u.1,(((u.2.1,u.2.2.1),u.2.2.2.1),u.2.2.2.2))) g

def selected (U V W : Finset Quad) := accepted .one U ∪ accepted .fast V ∪ accepted .mid W

theorem exactCount (U V W : Finset Quad) :
    (selected U V W).card=U.card + 73 * V.card + 73 * W.card := by
  have d {s t : Start} {X Y : Finset Quad} (n : s ≠ t) :
      Disjoint (accepted s X) (accepted t Y) :=
    (Four62.apart n).mono (filter_subset _ _) (filter_subset _ _)
  rw [selected,card_union_of_disjoint (disjoint_union_left.mpr
      ⟨d (by decide),d (by decide)⟩),card_union_of_disjoint (d (by decide)),
    exactSlice,exactSlice,exactSlice,show weight .one=1 by rfl,one_mul]
  rfl

open scoped Classical in
theorem exactMachines (U V W : Finset Quad) :
    ((selected U V W).image machine).card=U.card + 73 * V.card + 73 * W.card :=
  (card_image_of_injective _ faithful).trans (exactCount U V W)

end Goldbach18.Join63
#print axioms Goldbach18.Join63.realize
#print axioms Goldbach18.Join63.image_eq
#print axioms Goldbach18.Join63.exactSlice
#print axioms Goldbach18.Join63.exactCount
#print axioms Goldbach18.Join63.exactMachines
