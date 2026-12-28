import RMask64
/-! Three removed digits on a row, and an example of a single R0 wildcard. -/
set_option autoImplicit false
set_option maxHeartbeats 31000000
set_option maxRecDepth 14000
namespace Goldbach18.RMask64
open Cross49 Masks61

def shortRow : Log :=
  [(⟨none,some 71,none,none,some 0⟩,.stop 3 2 6 (-4)),
   (⟨none,some 71,none,none,some 1⟩,.stop 3 2 7 (-3)),
   (⟨none,some 71,none,none,some 2⟩,.stop 3 2 7 (-3))]

theorem shortAudit : audit .fast shortRow=true := by decide +kernel
theorem shortMask : removed shortRow (59,71,22,52)=7 := by decide +kernel

def wildcard : Log := [(⟨some 17,none,none,none,none⟩,.drift 2 2 0 false 9 3)]

theorem wildcardAudit : audit .fast wildcard=true := by decide +kernel

theorem wildcardReject {w : Word} {z : Fin 18} (h : w ∈ space (plan .fast true true))
    (e : w 12=17) : ¬Valid (machine w) 14 z := by
  refine closed (D:=wildcard) (s:=.fast) (w:=w) (z:=z) wildcardAudit h ?_
  simp only [row,e]
  simp [removed,wildcard,mask,accepts,column]

end Goldbach18.RMask64
#print axioms Goldbach18.RMask64.shortAudit
#print axioms Goldbach18.RMask64.shortMask
#print axioms Goldbach18.RMask64.wildcardAudit
#print axioms Goldbach18.RMask64.wildcardReject
