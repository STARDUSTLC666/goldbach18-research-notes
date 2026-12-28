import CheckMerge64
import TestRule64
import Outcome64
/-! A collision invisible to the earlier interval, parity and forced-path
checks. The last consulted action in either path still leaves the next
transition unknown. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
namespace Goldbach18.Rule64
open Masks61 Patch60 Cross49

/-- Keep only the first three ones of the right block. -/
def trimRight : Plan := fun i =>
  match i.val with
  | 29 => some 60
  | 28 => some 7
  | 3 => some 12
  | 5 => some 16
  | 7 => some 20
  | 9 => some 19
  | 8 | 10 => some 21
  | _ => none

theorem concealed :
    ¬Change62.ClashAt 2 2 8 2 6 16 ∧ ¬Change62.ClashAt 2 6 16 2 2 8 ∧
    verify trimRight 2 2 8 2 6 16=false ∧ verify trimRight 2 6 16 2 2 8=false ∧
    compatible 2 2 2 6=false ∧
    audit (machine (Change62.partialWord trimRight)) 2 2 8 2 6 16=true := by
  decide +kernel

theorem noTrimRight {w : Word} {z : Fin 18} (h : w ∈ space trimRight) :
    ¬Valid (machine w) 14 z :=
  auditSpace h concealed.2.2.2.2.2

theorem costs :
    compatible 3 4 2 5=true ∧ bill 1 3 4=18 ∧
    audit (machine (Change62.partialWord (set20 39))) 3 4 8 2 5 4=true ∧
    compatible 2 2 4 2=true ∧ crossing 2 2 4 2=14 ∧
    audit (machine (Change62.partialWord strip2)) 2 2 0 4 2 2=true ∧
    audit (machine (Change62.partialWord strip2)) 4 2 2 2 2 0=true ∧
    audit (machine (Change62.partialWord strip2)) 2 2 0 2 2 0=false := by
  decide +kernel

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.concealed
#print axioms Goldbach18.Rule64.noTrimRight
#print axioms Goldbach18.Rule64.costs
