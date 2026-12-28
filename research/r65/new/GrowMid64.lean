import GrowthLog64
/-! Finite-termination growth certificates with no assumptions on the other slots. -/
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 24000
namespace Goldbach18.Grow64
open Cross49 Masks61 RMask64

def mid : List Proof :=
  [⟨⟨none,some 64,some 22,some 23,some 32⟩,7,2,62,1,[true,true,true,true,true,false,true,false,true,true,true]⟩,
   ⟨⟨none,some 64,some 22,some 23,some 46⟩,7,2,58,1,[true,true,true,true,true,false,true,false,true,true,true]⟩,
   ⟨⟨some 23,some 64,some 22,none,some 45⟩,2,3,35,2,[false,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 23,some 5,some 45⟩,2,3,59,0,[true,true,false,false,true,true,false,false,true,false,false,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 23,some 5,some 50⟩,2,3,34,0,[true,true,true,true,true,false,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 44,some 5,none⟩,2,3,34,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 50,some 5,none⟩,2,3,32,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 44,some 64,some 23,some 23,some 45⟩,5,2,75,1,[true,true,true,true,true,false,false,true,false,true,true,true]⟩,
   ⟨⟨some 44,some 64,some 23,some 43,some 45⟩,5,2,81,1,[true,true,true,true,true,false,false,true,false,true,true,true]⟩,
   ⟨⟨some 45,some 64,some 22,none,none⟩,2,3,33,2,[true,true,true,true]⟩,
   ⟨⟨some 46,some 64,some 23,some 45,some 5⟩,2,3,53,1,[true,true,true,false,false,true,true,true,true,true,true,true]⟩]

theorem midOk : test .mid mid=true := by decide +kernel

theorem midReject {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (hit : (bits mid (row w)).testBit (w 34).val=true) : ¬Valid (machine w) 14 z :=
  conflict (s:=.mid) (D:=mid) (w:=w) (z:=z) midOk h hit

end Goldbach18.Grow64
#print axioms Goldbach18.Grow64.midOk
#print axioms Goldbach18.Grow64.midReject
