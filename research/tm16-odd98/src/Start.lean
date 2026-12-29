import Observe
/-! The first four passages through M00 have odd run lengths. -/
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
namespace TM16.Bridge
open ZeroStart S

def started : Zipper S := ⟨M,pad true 7 (pad false 4 []),[true,false,true,true]⟩

theorem boot : iter watch (seed D) 2286 = some started := by rfl

end TM16.Bridge
#print axioms TM16.Bridge.boot
