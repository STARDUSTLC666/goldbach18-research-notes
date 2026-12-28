import CountFour62
import FourOne62
import FourFast62
import FourMid62
/-! Accounting for all simultaneous edits of G0,K0,L0,M0.
The count is a lower bound on failure. No sufficiency claim is made. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace Goldbach18.Four62
open Cross49 Patch60 Masks61 Change62 Finset

theorem limit (T : Finset Word) (h : T ⊆ «universe»)
    (v : ∀ w ∈ T, ∃ z, Valid (machine w) 14 z) :
    T.card ≤ 207633328 := by
  have a : T.card ≤ vol oneMask + 73*vol fastMask + 73*vol midMask := by
    apply bound T oneMask fastMask midMask h
    · intro w m q
      obtain ⟨_,r⟩ := v w m
      rw [← oneExact]
      exact passes (s:=.one) (w:=w) (t:=oneTests) q r oneCheck
    · intro w m q
      obtain ⟨_,r⟩ := v w m
      rw [← fastExact]
      exact passes (s:=.fast) (w:=w) (t:=fastTests) q r fastCheck
    intro w m q
    obtain ⟨_,r⟩ := v w m
    rw [← midExact]
    exact passes (s:=.mid) (w:=w) (t:=midTests) q r midCheck
  rw [oneCount,fastCount,midCount] at a
  exact a

open scoped Classical in
theorem expanded :
    («universe».image machine).card=4174541427 ∧
    ∃ U : Finset (Machine 18), U ⊆ «universe».image machine ∧ 3966908099 ≤ U.card ∧
      ∀ M ∈ U, ∀ z, ¬Valid M 14 z := by
  let V := «universe».filter (fun w => ∃ z, Valid (machine w) 14 z)
  have sub : V ⊆ «universe» := filter_subset _ _
  have h := limit V sub (fun _ j => (mem_filter.mp j).2)
  refine ⟨(card_image_of_injective _ faithful).trans size,
    («universe» \ V).image machine,image_mono machine sdiff_subset,?_,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sub,size]
    omega
  intro M g z r
  obtain ⟨w,m,rfl⟩ := mem_image.mp g
  obtain ⟨a,b⟩ := mem_sdiff.mp m
  exact b (mem_filter.mpr ⟨a,z,r⟩)

end Goldbach18.Four62
#print axioms Goldbach18.Four62.limit
#print axioms Goldbach18.Four62.expanded
