import Count64
/-! An optional certificate that later screens really refine R63.
Checking 73 mask rows per edge suffices for inclusion of full tables. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 3000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

def old : Start → Net
  | .one => oneNet
  | .fast => fastNet
  | .mid => midNet

def Refines (A B : Net) : Prop :=
  ∀ i : Digit,
    (A.gk i &&& B.gk i)=A.gk i ∧ (A.gl i &&& B.gl i)=A.gl i ∧
    (A.gm i &&& B.gm i)=A.gm i ∧ (A.kl i &&& B.kl i)=A.kl i ∧
    (A.km i &&& B.km i)=A.km i ∧ (A.lm i &&& B.lm i)=A.lm i

instance (A B : Net) : Decidable (Refines A B) := by
  unfold Refines
  infer_instance

lemma inheritGood {A B : Net} (r : Refines A B) {g k l m : Digit}
    (p : Good A g k l m) : Good B g k l m := by
  have lift {x y i : ℕ} (e : (x &&& y)=x) (h : x.testBit i=true) : y.testBit i=true := by
    have u : (x &&& y).testBit i=true := by rw [e,h]
    rw [Nat.testBit_and,Bool.and_eq_true] at u
    exact u.2
  obtain ⟨a,b,c,d,e,f⟩ := p
  exact ⟨lift (r g).1 a,lift (r g).2.1 b,lift (r g).2.2.1 c,
    lift (r k).2.2.2.1 d,lift (r k).2.2.2.2.1 e,lift (r l).2.2.2.2.2 f⟩

def earlier := filtered oneNet fastNet midNet
def earlierTrio := shortlist oneNet fastNet midNet

theorem earlierSubset : earlier ⊆ Four62.«universe» :=
  Graph63.subset (pack oneNet (Join63.mask .one)) (pack fastNet (Join63.mask .fast))
    (pack midNet (Join63.mask .mid))

theorem sliceSub {s : Start} {b : Branch} {A B : Net} (r : Refines A B) :
    Join63.accepted s (part s b A) ⊆ Join63.accepted s (pack B (Join63.mask s)) := by
  intro w h
  obtain ⟨t,⟨x,y,z,q⟩,_,p⟩ := (member (s:=s) (b:=b) (A:=A) (w:=w)).mp h
  refine mem_filter.mpr ⟨t,List.mem_toFinset.mpr ?_⟩
  exact contains B _ _ _ _ ⟨x,y,z,q,inheritGood r p⟩

variable (F : Family) (r : ∀ s b, Refines (F s b) (old s))

include r in
theorem branchSub (b : Branch) : branch F b ⊆ earlier :=
  union_subset_union
    (union_subset_union (sliceSub (s:=.one) (b:=b) (r .one b))
      (sliceSub (s:=.fast) (b:=b) (r .fast b))) (sliceSub (s:=.mid) (b:=b) (r .mid b))

include r in
theorem keptSub : kept F ⊆ earlier :=
  union_subset (union_subset (branchSub F r .g) (branchSub F r .k)) (branchSub F r .all)

include r in
theorem trioSub : trio F ⊆ earlierTrio := by
  rw [trioEq,earlierTrio,splits]
  exact filter_subset_filter _ (keptSub F r)

include r in
theorem allSub : branch F .all ⊆ earlier \ earlierTrio := by
  intro w h
  refine mem_sdiff.mpr ⟨branchSub F r .all h,?_⟩
  rw [earlierTrio,splits]
  exact fun q => (mem_filter.mp q).2.elim (label F h).1 (label F h).2

end Goldbach18.Count64
#print axioms Goldbach18.Count64.inheritGood
#print axioms Goldbach18.Count64.earlierSubset
#print axioms Goldbach18.Count64.sliceSub
#print axioms Goldbach18.Count64.branchSub
#print axioms Goldbach18.Count64.keptSub
#print axioms Goldbach18.Count64.trioSub
#print axioms Goldbach18.Count64.allSub
