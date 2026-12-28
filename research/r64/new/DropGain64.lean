import Tripdrop64
/-! Compare the final filter against R63. A list matching the entire
volume of a local branch eliminates that branch in every R0 extension. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

open scoped Classical in
structure DropGain (F : Family) (D : Tripdrop) (x m : ℕ) : Prop where
  subThree : trimmed F D ⊆ earlierTrio
  subFour : branch F .all ⊆ earlier \ earlierTrio
  subTotal : remaining F D ⊆ earlier
  three : ((earlierTrio \ trimmed F D).image machine).card=973875-x
  four : (((earlier \ earlierTrio) \ branch F .all).image machine).card=41500230-m
  total : ((earlier \ remaining F D).image machine).card=42474105-(x+m)
  bad : ∀ M ∈ (earlier \ remaining F D).image machine, ∀ a z, ¬Spec M a 14 z

theorem dropGain {F : Family} {D : Tripdrop} {x m d : ℕ}
    (r : ∀ s b, Refines (F s b) (old s)) (p : DropReport F D x m d) : DropGain F D x m := by
  classical
  have et : earlierTrio.card=973875 := Graph63.narrowResult.1
  have ea : (earlier \ earlierTrio).card=41500230 := Graph63.narrowResult.2.1
  have ek : earlier.card=42474105 :=
    (card_image_of_injective earlier faithful).symm.trans Graph63.mainResult.2.1
  have st : trimmed F D ⊆ earlierTrio := sdiff_subset.trans (trioSub F r)
  have sa := allSub F r
  have sk := (remainingSub F D).trans (keptSub F r)
  refine ⟨st,sa,sk,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset st,et,p.threeSize]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sa,ea,p.fourSize]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sk,ek,p.totalSize]
  intro M h
  obtain ⟨w,q,rfl⟩ := mem_image.mp h
  obtain ⟨g,u⟩ := mem_sdiff.mp q
  exact p.bad (machine w) (mem_image.mpr ⟨w,mem_sdiff.mpr ⟨earlierSubset g,u⟩,rfl⟩)

theorem saturated {s : Start} {b : Branch} {A : Net} {L : List Quad} {n : ℕ}
    (f : Fits s b A) (e : volume s b A=n) (t : DropCheck s b A L n) (r : NoHit s L)
    {w : Word} {z : Fin 18} (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) : ¬InBranch b w := by
  have eq : L.toFinset=part s b A :=
    eq_of_subset_of_card_le t.inside (((partSize s b A).trans e).trans t.count.symm).le
  intro q
  have u := localFit (s:=s) (w:=w) (A:=A) (b:=b) f h v q
  rw [←eq] at u
  exact NoHit.absent (s:=s) (L:=L) r v u

theorem forceFour {s : Start} {A B : Net} {L K : List Quad} {i j : ℕ}
    (f : Fits s .g A) (x : volume s .g A=i) (p : DropCheck s .g A L i) (a : NoHit s L)
    (g : Fits s .k B) (y : volume s .k B=j) (q : DropCheck s .k B K j) (c : NoHit s K)
    {w : Word} {z : Fin 18} (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z) :
    w 12≠59 ∧ w 20≠64 ∧ w 22≠56 ∧ w 24≠56 := by
  obtain ⟨l,m,u⟩ := Four62.three (s:=s) (w:=w) h v
  refine ⟨?_,?_,l,m⟩
  · exact fun b => saturated f x p a h v ⟨b,u.resolve_left (not_not.mpr b)⟩
  exact fun b => saturated g y q c h v ⟨u.resolve_right (not_not.mpr b),b⟩

end Goldbach18.Count64
#print axioms Goldbach18.Count64.dropGain
#print axioms Goldbach18.Count64.saturated
#print axioms Goldbach18.Count64.forceFour
