import Grid66
import SparseAll66
import PointAll66
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 40000
namespace Goldbach18.Sets66

def combined : Batch := sparseAll ++ pointAll

theorem combinedOk : safe .one combined=true := plus sparseAllOk pointAllOk

theorem checked : fullCheck Cuts64.oneBaseNet (Count64.pool .one .all) combined=true := by
  decide +kernel

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.combinedOk
#print axioms Goldbach18.Sets66.checked
