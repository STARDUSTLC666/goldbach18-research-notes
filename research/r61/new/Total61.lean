import Patterns61
import Volume61
/-! Exact size of this particular disjoint family. The conclusion
counts labelled tables, not equivalence classes or search survivors. -/
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 50000
namespace Goldbach18.Masks61
open Finset Cross49

def total : ℕ := 650505033587400781215916160153

theorem disjoint : patterns.Pairwise Apart := by decide +kernel

theorem sum : (patterns.map volume).sum = total := by decide +kernel

theorem size : (group patterns).card=total := (count patterns disjoint).trans sum

theorem rejected (w : Word) (h : w ∈ group patterns) :
    act (machine w) 0 false=none ∧ ∀ z, ¬ Valid (machine w) 14 z := by
  obtain ⟨p,t,s⟩ := mem_biUnion.mp h
  exact ⟨halt s,invalid s (List.all_eq_true.mp checked p (List.mem_toFinset.mp t))⟩

theorem labelled :
    ∃ S : Finset (Machine 18), S.card=total ∧ ∀ M ∈ S,
      act M 0 false=none ∧ ∀ z, ¬Valid M 14 z := by
  classical
  refine ⟨(group patterns).image machine,(card_image_of_injective _ faithful).trans size,?_⟩
  intro M h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  exact rejected w hw

end Goldbach18.Masks61
#print axioms Goldbach18.Masks61.disjoint
#print axioms Goldbach18.Masks61.sum
#print axioms Goldbach18.Masks61.size
#print axioms Goldbach18.Masks61.labelled
