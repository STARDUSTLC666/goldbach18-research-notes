import Coupled62
/-! A four-partite graph represented by binary neighbor masks. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace Goldbach18.Graph63
open Finset Masks61

structure Net where
  gk : Digit → ℕ
  gl : Digit → ℕ
  gm : Digit → ℕ
  kl : Digit → ℕ
  km : Digit → ℕ
  lm : Digit → ℕ

def Good (A : Net) (g k l m : Digit) :=
  (A.gk g).testBit k.val=true ∧ (A.gl g).testBit l.val=true ∧
  (A.gm g).testBit m.val=true ∧ (A.kl k).testBit l.val=true ∧
  (A.km k).testBit m.val=true ∧ (A.lm l).testBit m.val=true

instance (A : Net) (g k l m : Digit) : Decidable (Good A g k l m) := by
  unfold Good
  infer_instance

lemma last {A : Net} {g k l m : Digit} (u : Good A g k l m) :
    (A.lm l).testBit m.val=true := u.2.2.2.2.2

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.last
