import Choice63
/-! Partition the four-variable graph filter into the cases where
G0 or K0 is unchanged. No search through all the R0 choices is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
namespace Goldbach18.Graph63
open Finset Masks61 Four62

def fixedOne (t : Quad) := t.1=59 ∨ t.2.1=64
instance (t : Quad) : Decidable (fixedOne t) := by unfold fixedOne;infer_instance

def smaller (A : Net) (B : Allow) := (pack A B).filter fixedOne

def sideG (A : Net) (B : Allow) := (picks A [59] B.k B.l B.m).toFinset
def sideK (A : Net) (B : Allow) := (picks A B.g [64] B.l B.m).toFinset

lemma bothSides (A : Net) (B : Allow) (x : (59:Digit) ∈ B.g) (y : (64:Digit) ∈ B.k) :
    smaller A B=sideG A B ∪ sideK A B := by
  ext t
  obtain ⟨g,k,l,m⟩ := t
  simp only [smaller,pack,sideG,sideK,mem_union,mem_filter,List.mem_toFinset,
    mem_picks,fixedOne,List.mem_singleton]
  constructor
  · rintro ⟨⟨a,b,c,d,e⟩,r|r⟩
    · exact .inl ⟨r,b,c,d,e⟩
    exact .inr ⟨a,r,c,d,e⟩
  rintro (⟨rfl,b,c,d,e⟩|⟨a,rfl,c,d,e⟩)
  · exact ⟨⟨x,b,c,d,e⟩,.inl rfl⟩
  exact ⟨⟨a,y,c,d,e⟩,.inr rfl⟩

lemma separate (A : Net) (B : Allow) (u : (A.gk 59).testBit 64=false) :
    Disjoint (sideG A B) (sideK A B) := by
  apply disjoint_left.mpr
  rintro ⟨g,k,l,m⟩ a b
  simp only [sideG,sideK,List.mem_toFinset,mem_picks,List.mem_singleton] at a b
  obtain ⟨rfl,_,_,_,q⟩ := a
  obtain ⟨_,rfl,_,_,_⟩ := b
  exact Bool.false_ne_true (u.symm.trans q.1)

lemma smallerSize (A : Net) (s : Start) (u : (A.gk 59).testBit 64=false) :
    let B := Join63.mask s
    (smaller A B).card = cost A [59] B.k B.l B.m + cost A B.g [64] B.l B.m := by
  have v : (59:Digit) ∈ (Join63.mask s).g ∧ (64:Digit) ∈ (Join63.mask s).k ∧
      (Join63.mask s).g.Nodup ∧ (Join63.mask s).k.Nodup ∧
      (Join63.mask s).l.Nodup ∧ (Join63.mask s).m.Nodup := by
    cases s <;> decide +kernel
  obtain ⟨x,y,g,k,l,m⟩ := v
  dsimp only
  rw [bothSides A _ x y,card_union_of_disjoint (separate A _ u)]
  exact congrArg₂ (· + ·) (exactCount A [59] _ _ _ (by simp) k l m)
    (exactCount A _ [64] _ _ g (by simp) l m)

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.bothSides
#print axioms Goldbach18.Graph63.separate
#print axioms Goldbach18.Graph63.smallerSize
