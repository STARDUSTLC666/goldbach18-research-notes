import LampBase
/-! The C0=1LQ, D1=1LC, C1=0LJ startup. The 16 active states first
enter a valid (3,3) trial, then run off on the q=2 trajectory.
The unused state P has no incoming transitions from the active states. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace TM17.Phase.Lamp
open Shift

def startPad (l r : ℕ) : Tape 17 := ⟨2,zero l [],false,zero r []⟩
theorem onBlank (l r : ℕ) : view (startPad l r) = blank 2 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero l allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero r allZero_nil j

theorem boots : run (table winner) (blank 2) 116=some seed := by
  rw [←onBlank 8 3]
  exact iterate_sound (show Go (table winner) 116 (startPad 8 3) (point 3 3 [] []) from
    by unfold Go;decide +kernel)

theorem firstExit : run (table winner) (blank 2) 248=some (view (out 6 1 [] [])) := by
  rw [←onBlank 8 5]
  exact iterate_sound (show Go (table winner) 248 (startPad 8 5) (out 6 1 [] []) from
    by unfold Go;decide +kernel)

def leftOver := one 6 [false]

theorem leaves : run (table winner) (blank 2) 597=some (epoch 3 leftOver) := by
  rw [←onBlank 11 7]
  exact iterate_sound (show Go (table winner) 597 (startPad 11 7) (state 3 leftOver []) from
    by unfold Go;decide +kernel)

theorem neverStops (t : ℕ) : run (table winner) (blank 2) t≠none :=
  escape leaves t

theorem noCycle {i j : ℕ} (lt : i<j) :
    run (table winner) (blank 2) i ≠ run (table winner) (blank 2) j :=
  distinct leaves lt

end TM17.Phase.Lamp
#print axioms TM17.Phase.Lamp.boots
#print axioms TM17.Phase.Lamp.firstExit
#print axioms TM17.Phase.Lamp.leaves
#print axioms TM17.Phase.Lamp.noCycle
