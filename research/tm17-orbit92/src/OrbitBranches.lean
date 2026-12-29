import OrbitCheck
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
namespace TM17.OrbitCheck
theorem branch0 : closed 2 (fill core 7 (false,false,4))=true := by decide +kernel
theorem branch1 : closed 2 (fill core 7 (false,true,4))=true := by decide +kernel
theorem branch2 : closed 2 (fill core 7 (true,false,4))=true := by decide +kernel
theorem branch3 : closed 2 (fill core 7 (true,true,4))=true := by decide +kernel
end TM17.OrbitCheck
