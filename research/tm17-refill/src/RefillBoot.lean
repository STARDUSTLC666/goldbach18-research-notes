import RefillPulse
/-! From A on the genuinely blank tape to a standard row of size 28. -/
set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 17000000
namespace TM17.Refill

def seed : Tape 17 := R 0 (zero 2 []) (zero 58 [])

theorem startup : Go machine 5571 seed (row 28 [] (zero 26 [])) := by rfl

theorem seedBlank : view seed=blank 0 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc i => exact allZero_zero 2 allZero_nil i
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ j => exact allZero_zero 57 allZero_nil j

theorem fromZero :
    run machine (blank 0) 5571=some (view (row 28 [] (zero 26 []))) := by
  rw [←seedBlank];exact iterate_sound startup

end TM17.Refill
#print axioms TM17.Refill.startup
#print axioms TM17.Refill.fromZero

