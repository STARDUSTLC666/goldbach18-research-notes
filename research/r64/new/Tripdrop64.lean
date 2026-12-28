import DropSet64
/-! Deduct precisely the listed tables. The all-changed branch is untouched. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

open scoped Classical in
structure DropReport (F : Family) (D : Tripdrop) (x m d : ℕ) : Prop where
  sub : dropped D ⊆ trio F
  diff : remaining F D = kept F \ dropped D
  formerSize : (trio F).card=x+d
  removedSize : (dropped D).card=d
  threeSize : (trimmed F D).card=x
  fourSize : (branch F .all).card=m
  totalSize : (remaining F D).card=x+m
  spaceSize : (Four62.«universe».image machine).card=4174541427
  removedMachines : ((dropped D).image machine).card=d
  threeMachines : ((trimmed F D).image machine).card=x
  fourMachines : ((branch F .all).image machine).card=m
  totalMachines : ((remaining F D).image machine).card=x+m
  ruledOut : ((Four62.«universe» \ remaining F D).image machine).card=4174541427-(x+m)
  needThree : ∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
    w 12=59 ∨ w 20=64 → w ∈ trimmed F D
  need : ∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
    w ∈ remaining F D
  removedBad : ∀ M ∈ (dropped D).image machine, ∀ a z, ¬Spec M a 14 z
  bad : ∀ M ∈ (Four62.«universe» \ remaining F D).image machine, ∀ a z, ¬Spec M a 14 z

theorem dropFinish {F : Family} {D : Tripdrop} {N : Lengths} {n m : ℕ}
    (h : Report F n m) (t : CheckedDrops F D N) (r : SafeDrops D) :
    DropReport F D (n-dropTotal N) m (dropTotal N) := by
  classical
  have le : dropTotal N ≤ n := by
    rw [←t.size,←h.1]
    exact card_le_card t.sub
  have tr : (trimmed F D).card=n-dropTotal N := by
    rw [trimmed,card_sdiff_of_subset t.sub,h.1,t.size]
  have d : Disjoint (trimmed F D) (branch F .all) := (noOverlap F).mono_left sdiff_subset
  have ke : (remaining F D).card=n-dropTotal N + m := by
    rw [remaining,card_union_of_disjoint d,tr,h.2.1]
  have sub : remaining F D ⊆ Four62.«universe» :=
    (remainingSub F D).trans (keptIn F)
  have now {w : Word} {z : Fin 18} (u : w ∈ Four62.«universe»)
      (v : Valid (machine w) 14 z) : w ∈ remaining F D := by
    rw [t.difference]
    exact mem_sdiff.mpr ⟨h.2.2.2.2.2.2.2.2.2.1 u v,r.avoid v⟩
  refine ⟨t.sub,t.difference,h.1.trans (Nat.sub_add_cancel le).symm,t.size,tr,h.2.1,ke,
    h.2.2.2.1,(card_image_of_injective _ faithful).trans t.size,
    (card_image_of_injective _ faithful).trans tr,h.2.2.2.2.2.1,
    (card_image_of_injective _ faithful).trans ke,?_,?_,@now,?_,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sub,Four62.size,ke]
  · intro w z u v a
    rw [trimEq]
    exact mem_filter.mpr ⟨now u v,a⟩
  · intro M q a z v
    obtain ⟨w,p,rfl⟩ := mem_image.mp q
    exact r.avoid (valid v) p
  intro M q a z v
  obtain ⟨w,p,rfl⟩ := mem_image.mp q
  obtain ⟨u,k⟩ := mem_sdiff.mp p
  exact k (now u (valid v))

end Goldbach18.Count64
#print axioms Goldbach18.Count64.dropFinish
