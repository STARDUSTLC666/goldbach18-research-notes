import Rule64
/-! Examples not rejected by the earlier output-interval test.
Unknown entries do not participate in the displayed traces. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 7000
namespace Goldbach18.Rule64
open Masks61 Patch60 Cross49

def set20 (v : Digit) : Plan := fun i =>
  if i.val=20 then some v else Change62.fill .one (none,none,none) i

def strip2 : Plan := fun i =>
  if i.val=29 then some 7 else if i.val=3 then some 59 else none

theorem evenLoop :
    ¬Change62.Terminates 3 5 ∧ verify (set20 6) 3 5 6 3 5 2=true := by
  unfold Change62.Terminates
  decide +kernel

theorem sameRow :
    ¬Change62.ClashAt 3 4 8 2 5 4 ∧ ¬Change62.ClashAt 2 5 4 3 4 8 ∧
    Through 3 4 2 5 ∧ verify (set20 39) 3 4 8 2 5 4=true := by
  decide +kernel

theorem evenAcross :
    ¬Change62.Terminates 2 2 ∧ ¬Change62.Terminates 4 2 ∧
    Through 2 2 4 2 ∧ verify strip2 2 2 0 4 2 2=true := by
  unfold Change62.Terminates
  decide +kernel

theorem noStrip {w : Word} {z : Fin 18} (h : w ∈ space strip2) :
    ¬Valid (machine w) 14 z :=
  sound h evenAcross.2.2.2

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.evenLoop
#print axioms Goldbach18.Rule64.sameRow
#print axioms Goldbach18.Rule64.evenAcross
#print axioms Goldbach18.Rule64.noStrip
