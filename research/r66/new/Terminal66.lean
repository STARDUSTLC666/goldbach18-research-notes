import Seal66
import Cover66
/-! A universal negative statement on the template with R0 fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
namespace Goldbach18.Sets66
open Cross49 Masks61

theorem noOne {w : Word} {z : Fin 18}
    (h : w ∈ space (plan .one true true)) : ¬Valid (machine w) 14 z :=
  closeOne (D:=combined) (w:=w) (z:=z) combinedOk checked h

theorem noOneSpec {w : Word} (h : w ∈ space (plan .one true true)) (a z : Fin 18) :
    ¬Spec (machine w) a 14 z := fun v => noOne (w:=w) h (valid v)

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.noOne
#print axioms Goldbach18.Sets66.noOneSpec
