import Observe
/-! Boot into the first general row, 4+4. -/
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
namespace TM16.Bridge
open ZeroStart S

def started : Zipper S := ⟨M,pad true 2 (pad false 5 []),[true,false,true,true,true]⟩

theorem boot : iter watch (seed D) 236 = some started := by rfl

end TM16.Bridge
#print axioms TM16.Bridge.boot
