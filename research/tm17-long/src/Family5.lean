import FamilyPlan
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked
theorem proof5 : certified machine5 18641911 7 (itinerary 5)=true := by decide +kernel
theorem result5 : Reject (fill machine5) 18641911 := reject proof5 (by decide)
end TM17.Long.Family
#print axioms TM17.Long.Family.result5
