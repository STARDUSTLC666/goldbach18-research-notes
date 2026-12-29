import Polarity
/-! Boot into the first general row, 4+4. -/
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
namespace TM100.Flip
open ZeroStart S

def started : Zipper S := ⟨M,pad true 2 (pad false 6 []),[true,false,true,true,true]⟩

theorem boot : iter go (seed H) 246 = some started := by rfl

end TM100.Flip
#print axioms TM100.Flip.boot
