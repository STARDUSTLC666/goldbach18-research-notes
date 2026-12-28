import Necessary62
/-! Using the new joint clause in the four-position count.
Split on whether G0 changes. In the second piece K0 must change. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
namespace Goldbach18.Four62
open Cross49 Masks61 Finset

def piece (b : Bool) (B : Allow) : Allow :=
  if b then { B with g := B.g.filter (fun x => decide (x≠59)) }
  else { B with g := [59], k := B.k.filter (fun x => decide (x≠64)) }

def used (b : Bool) (w : Word) := decide (w 12 ≠ 59)=b
instance (b : Bool) (w : Word) : Decidable (used b w) := by unfold used;infer_instance

theorem applyCut {w : Word} {b : Bool} {B : Allow} (p : Pass B w) (e : used b w)
    (q : w 12≠59 ∨ w 20≠64) : Pass (piece b B) w := by
  unfold used at e
  cases b
  · have f : w 12=59 := by simpa using e
    exact ⟨List.mem_singleton.mpr f,
      List.mem_filter.mpr ⟨p.2.1,decide_eq_true (q.resolve_left (not_not.mpr f))⟩,p.2.2⟩
  exact ⟨List.mem_filter.mpr ⟨p.1,e⟩,p.2⟩

def budget (b : Bool) := vol (piece b oneMask) +
  73*vol (piece b fastMask) + 73*vol (piece b midMask)

theorem account : budget true + budget false = 207457612 := by decide +kernel

theorem cut (T : Finset Word) (h : T ⊆ «universe»)
    (v : ∀ w ∈ T, ∃ z, Valid (machine w) 14 z) (b : Bool) :
    (T.filter (used b)).card ≤ budget b := by
  apply bound _ (piece b oneMask) (piece b fastMask) (piece b midMask)
    (Subset.trans (filter_subset _ _) h)
  · intro w m q
    obtain ⟨f,e⟩ := mem_filter.mp m
    obtain ⟨_,r⟩ := v w f
    apply applyCut _ e (three (s:=.one) (w:=w) q r).2.2
    rw [←oneExact]
    exact passes (s:=.one) (w:=w) (t:=oneTests) q r oneCheck
  · intro w m q
    obtain ⟨f,e⟩ := mem_filter.mp m
    obtain ⟨_,r⟩ := v w f
    apply applyCut _ e (three (s:=.fast) (w:=w) q r).2.2
    rw [←fastExact]
    exact passes (s:=.fast) (w:=w) (t:=fastTests) q r fastCheck
  intro w m q
  obtain ⟨f,e⟩ := mem_filter.mp m
  obtain ⟨_,r⟩ := v w f
  apply applyCut _ e (three (s:=.mid) (w:=w) q r).2.2
  rw [←midExact]
  exact passes (s:=.mid) (w:=w) (t:=midTests) q r midCheck

theorem jointLimit (T : Finset Word) (h : T ⊆ «universe»)
    (v : ∀ w ∈ T, ∃ z, Valid (machine w) 14 z) : T.card ≤ 207457612 := by
  have eq : T.filter (used true) ∪ T.filter (used false) = T := by
    ext w
    simp only [mem_union,mem_filter,used]
    cases decide (w 12≠59) <;> simp
  calc
    T.card = (T.filter (used true) ∪ T.filter (used false)).card := congrArg _ eq.symm
    _ ≤ _ := card_union_le _ _
    _ ≤ budget true + budget false := Nat.add_le_add (cut T h v true) (cut T h v false)
    _ = _ := account

open scoped Classical in
theorem combined :
    («universe».image machine).card=4174541427 ∧
    ∃ U : Finset (Machine 18), U ⊆ «universe».image machine ∧ 3967083815 ≤ U.card ∧
      ∀ M ∈ U, ∀ z, ¬Valid M 14 z := by
  let V := «universe».filter (fun w => ∃ z, Valid (machine w) 14 z)
  have sub : V ⊆ «universe» := filter_subset _ _
  have h := jointLimit V sub (fun _ j => (mem_filter.mp j).2)
  refine ⟨(card_image_of_injective _ faithful).trans size,
    («universe» \ V).image machine,image_mono machine sdiff_subset,?_,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sub,size]
    omega
  intro M g z r
  obtain ⟨w,m,rfl⟩ := mem_image.mp g
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  exact b (mem_filter.mpr ⟨a,z,r⟩)

end Goldbach18.Four62
#print axioms Goldbach18.Four62.applyCut
#print axioms Goldbach18.Four62.account
#print axioms Goldbach18.Four62.cut
#print axioms Goldbach18.Four62.jointLimit
#print axioms Goldbach18.Four62.combined
