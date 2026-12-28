import GrowthLog64
/-! Finite-termination growth certificates with no assumptions on the other slots. -/
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 24000
namespace Goldbach18.Grow64
open Cross49 Masks61 RMask64

def fast : List Proof :=
  [⟨⟨some 23,some 64,some 22,none,some 45⟩,2,3,35,2,[true,true,true,true]⟩,
   ⟨⟨none,some 64,some 23,some 23,some 45⟩,3,25,98,2,[true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨none,some 64,some 23,some 43,some 45⟩,3,25,100,2,[true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨none,some 64,some 23,some 45,some 45⟩,3,25,96,2,[true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨none,some 64,some 23,some 45,some 47⟩,3,25,100,2,[true,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 23,some 5,some 44⟩,2,3,36,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 23,some 5,some 45⟩,2,3,67,0,[true,true,false,true,true,true,false,true,true,false,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 23,some 5,some 50⟩,2,3,34,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 44,some 5,none⟩,2,3,34,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 44,some 23,some 5⟩,2,3,36,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 50,some 5,none⟩,2,3,32,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 43,some 64,some 50,some 23,some 5⟩,2,3,34,0,[true,true,true,true,true,true,true,true,true]⟩,
   ⟨⟨some 45,some 64,some 22,none,none⟩,2,3,33,2,[true,true,true,true]⟩,
   ⟨⟨some 45,some 64,some 23,none,some 22⟩,2,3,35,2,[true,true,true,true]⟩,
   ⟨⟨some 45,some 64,some 23,some 45,some 5⟩,3,2,50,2,[true,true,true]⟩]

theorem fastOk : test .fast fast=true := by decide +kernel

theorem fastReject {w : Word} {z : Fin 18} (h : w ∈ space (plan .fast true true))
    (hit : (bits fast (row w)).testBit (w 34).val=true) : ¬Valid (machine w) 14 z :=
  conflict (s:=.fast) (D:=fast) (w:=w) (z:=z) fastOk h hit

end Goldbach18.Grow64
#print axioms Goldbach18.Grow64.fastOk
#print axioms Goldbach18.Grow64.fastReject
