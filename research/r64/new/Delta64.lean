import Refinement64
/-! Prove that the decrease in count equals the exact number of
previous survivors eliminated, for both edit counts and in total. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

open scoped Classical in
def Gain (F : Family) (n m : ℕ) : Prop :=
  trio F ⊆ earlierTrio ∧ branch F .all ⊆ earlier \ earlierTrio ∧ kept F ⊆ earlier ∧
  ((earlierTrio \ trio F).image machine).card=973875-n ∧
  (((earlier \ earlierTrio) \ branch F .all).image machine).card=41500230-m ∧
  ((earlier \ kept F).image machine).card=42474105-(n+m) ∧
  ∀ M ∈ (earlier \ kept F).image machine, ∀ a z, ¬Spec M a 14 z

theorem delta (F : Family) (r : ∀ s b, Refines (F s b) (old s)) {n m : ℕ}
    (h : Report F n m) : Gain F n m := by
  classical
  have et : earlierTrio.card=973875 := Graph63.narrowResult.1
  have ea : (earlier \ earlierTrio).card=41500230 := Graph63.narrowResult.2.1
  have ek : earlier.card=42474105 :=
    (card_image_of_injective earlier faithful).symm.trans Graph63.mainResult.2.1
  have st := trioSub F r
  have sa := allSub F r
  have sk := keptSub F r
  refine ⟨st,sa,sk,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset st,et,h.1]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sa,ea,h.2.1]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sk,ek,h.2.2.1]
  intro M p
  obtain ⟨w,q,rfl⟩ := mem_image.mp p
  obtain ⟨g,u⟩ := mem_sdiff.mp q
  exact h.2.2.2.2.2.2.2.2.2.2 (machine w)
    (mem_image.mpr ⟨w,mem_sdiff.mpr ⟨earlierSubset g,u⟩,rfl⟩)

end Goldbach18.Count64
#print axioms Goldbach18.Count64.delta
