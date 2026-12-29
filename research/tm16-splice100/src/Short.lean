import Splice
namespace Splice100
set_option maxRecDepth 16000
set_option maxHeartbeats 100000000
theorem gate : exclude (part false) 6=true := by decide +kernel
end Splice100
#print axioms Splice100.gate
