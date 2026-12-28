import FamilyPlan
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked
theorem proof3 : certified machine3 18635465 7 (itinerary 3)=true := by decide +kernel
theorem result3 : Reject (fill machine3) 18635465 := reject proof3 (by decide)
end TM17.Long.Family
#print axioms TM17.Long.Family.result3
