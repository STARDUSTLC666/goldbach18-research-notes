import SliceUnion61
import SliceCount61
/-! A local rejection count inside exactly the two pairs of edits
suggested by R60. This is independent of any search horizon. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
namespace Goldbach18.Masks61
open Finset Cross49

theorem net (s : Start) :
    (group patterns ∩ pool s).card =
      (subtotal s).1 + (subtotal s).2.1 - (subtotal s).2.2 := by
  have t := addBack s (group patterns)
  simp only [totalIn _ _ disjoint] at t
  unfold subtotal inPlan
  dsimp only
  omega

theorem inside : (group patterns ∩ search).card = 72131 := by
  rw [triple,net,net,net,one,fast,mid]
  decide +kernel

theorem finalCount : ∃ S T : Finset (Machine 18),
    S.card=1566579 ∧ T ⊆ S ∧ T.card=72131 ∧
    (∀ M ∈ S, ∃ w ∈ search, machine w=M) ∧
    ∀ M ∈ T, act M 0 false=none ∧ ∀ a z, ¬ Spec M a 14 z := by
  classical
  refine ⟨search.image machine,(group patterns ∩ search).image machine,
    (card_image_of_injective _ faithful).trans denominator,
    image_mono machine inter_subset_right,(card_image_of_injective _ faithful).trans inside,
    fun _ h => mem_image.mp h,?_⟩
  intro M h
  obtain ⟨w,m,rfl⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := rejected w (mem_inter.mp m).1
  exact ⟨a,fun _ z r => b z (valid r)⟩

end Goldbach18.Masks61
#print axioms Goldbach18.Masks61.net
#print axioms Goldbach18.Masks61.inside
#print axioms Goldbach18.Masks61.finalCount
