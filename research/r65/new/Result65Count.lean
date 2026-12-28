import RowSet65
/-! Exact counts of distinct three-change machines and the complement
excluded by behavioral certificates. No sufficiency claim for survivors. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
namespace Goldbach18.Rows65
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Finset

open scoped Classical in
structure Report (A B : Rows) (m : ℕ) : Prop where
  exactCover : both A B = trimmed nets drops
  population : tally A + tally B = m
  sub : survivors A B ⊆ trimmed nets drops
  subTotal : combined A B ⊆ remaining nets drops
  extract : survivors A B = (combined A B).filter (fun w => w 12=59 ∨ w 20=64)
  three : (survivors A B).card=m
  four : (branch nets .all).card=17404203
  total : (combined A B).card=m+17404203
  threeMachines : ((survivors A B).image machine).card=m
  fourMachines : ((branch nets .all).image machine).card=17404203
  totalMachines : ((combined A B).image machine).card=m+17404203
  newlyRemoved : ((trimmed nets drops \ survivors A B).image machine).card=93367-m
  removedFrom63 : ((earlierTrio \ survivors A B).image machine).card=973875-m
  ruledOut : ((Four62.«universe» \ combined A B).image machine).card=4174541427-(m+17404203)
  needThree : ∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
    w 12=59 ∨ w 20=64 → w ∈ survivors A B
  need : ∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
    w ∈ combined A B
  newBad : ∀ M ∈ (trimmed nets drops \ survivors A B).image machine, ∀ a z, ¬Spec M a 14 z
  outsideThree : ∀ {w : Word}, w ∈ Four62.«universe» → w 12=59 ∨ w 20=64 →
    w ∉ survivors A B → ∀ a z, ¬Spec (machine w) a 14 z
  bad : ∀ M ∈ (Four62.«universe» \ combined A B).image machine, ∀ a z, ¬Spec M a 14 z

theorem finish {A B : Rows} {x y : ℕ} (a : RowCheck .fast A 619 x) (b : RowCheck .mid B 660 y)
    (u : Guards .fast A) (v : Guards .mid B) : Report A B (x+y) := by
  classical
  have c := cover a b (by decide +kernel)
  have sub := threeSub c
  have inc := combinedSub c
  have t := threeSize a b
  have e := combinedSize c t
  have un : combined A B ⊆ Four62.«universe» :=
    inc.trans ((remainingSub nets drops).trans (keptIn nets))
  have et : earlierTrio.card=973875 := Graph63.narrowResult.1
  have es := sub.trans Cuts64.improvement.subThree
  have tr {w : Word} {z : Fin 18} (h : w ∈ Four62.«universe»)
      (p : Valid (machine w) 14 z) (f : w 12=59 ∨ w 20=64) : w ∈ survivors A B :=
    Rows65.needThree c u v (Cuts64.result.needThree h p f) p
  refine ⟨c,congrArg₂ (· + ·) a.2.1 b.2.1,sub,inc,splitEq c,t,Cuts64.result.fourSize,e,
    (card_image_of_injective _ faithful).trans t,Cuts64.result.fourMachines,
    (card_image_of_injective _ faithful).trans e,?_,?_,?_,@tr,fun {_} {_} => needAll c u v,
    ?_,?_,?_⟩
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset sub,Cuts64.result.threeSize,t]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset es,et,t]
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset un,Four62.size,e]
  · intro M q i z p
    obtain ⟨w,h,rfl⟩ := mem_image.mp q
    obtain ⟨g,k⟩ := mem_sdiff.mp h
    exact k (Rows65.needThree c u v g (valid p))
  · intro w h g k i z p
    exact k (tr h (valid p) g)
  intro M q i z p
  obtain ⟨w,h,rfl⟩ := mem_image.mp q
  obtain ⟨g,k⟩ := mem_sdiff.mp h
  exact k (needAll c u v g (valid p))

end Goldbach18.Rows65
#print axioms Goldbach18.Rows65.finish
