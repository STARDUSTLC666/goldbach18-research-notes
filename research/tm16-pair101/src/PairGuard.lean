import Pair16
/-! Direct concatenation of two rows for six gives a false halt. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
namespace TM101.Row
open ZeroStart S

def six (r : Bits) := pad false 2 (true::false::true::false::r)

theorem falseHalt :
    HasPair 6 ∧ Stops (tick prog) ⟨N,pad false 4 [],six (six [])⟩ 183 := by
  exact ⟨⟨3,3,by decide,by decide,rfl⟩,_,rfl,rfl⟩
end TM101.Row
#print axioms TM101.Row.falseHalt
