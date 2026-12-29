import PocketTest
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace TM17.Next.Pocket
open Cross
theorem tinyDone : ∀ s m, smallCheck s m=true := by
  decide +kernel

theorem twinDone : ∀ s i j, i<j → pairCheck s i j=true := by
  decide +kernel

end TM17.Next.Pocket
#print axioms TM17.Next.Pocket.tinyDone
#print axioms TM17.Next.Pocket.twinDone
