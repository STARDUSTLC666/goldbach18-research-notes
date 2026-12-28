import OneG64
import OneK64
import FastG64
import FastK64
import MidG64
import MidK64
import DropGain64
/-! Simultaneous cuts, then two conditioned nets per template. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 30000
namespace Goldbach18.Cuts64
open Cross49 Masks61 Patch60 Four62 Graph63 Count64

def nets : Count64.Family
  | .one, .g => oneGNet
  | .one, .k => oneKNet
  | .one, .all => oneBaseNet
  | .fast, .g => fastGNet
  | .fast, .k => fastKNet
  | .fast, .all => fastBaseNet
  | .mid, .g => midGNet
  | .mid, .k => midKNet
  | .mid, .all => midBaseNet

theorem fit : ∀ s b, Fits s b (nets s b)
  | .one, .g => oneGGood
  | .one, .k => oneKGood
  | .one, .all => oneBaseFits
  | .fast, .g => fastGGood
  | .fast, .k => fastKGood
  | .fast, .all => fastBaseFits
  | .mid, .g => midGGood
  | .mid, .k => midKGood
  | .mid, .all => midBaseFits

theorem smaller : ∀ s b, Refines (nets s b) (old s) := by
  intro s b
  cases s <;> cases b <;> decide +kernel

theorem intermediate : Count64.Report nets 177124 17404203 :=
  Count64.finish nets _ _ fit
    (congrArg₂ Nat.add (weighted nets .g oneGSize fastGSize midGSize)
       (weighted nets .k oneKSize fastKSize midKSize))
    (weighted nets .all oneBaseSize fastBaseSize midBaseSize)

end Goldbach18.Cuts64
#print axioms Goldbach18.Cuts64.fit
#print axioms Goldbach18.Cuts64.smaller
#print axioms Goldbach18.Cuts64.intermediate
