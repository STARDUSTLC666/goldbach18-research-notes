import KitSearch56
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 30000
namespace Goldbach18.Port56.Kit
theorem limit5 : search [2] 10 5=true := by decide +kernel
end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.limit5
