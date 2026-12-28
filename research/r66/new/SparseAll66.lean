import Sparse00x66
import Sparse01x66
import Sparse02x66
import Sparse03x66
import Sparse04x66
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Sets66
open Masks61 RMask64

def sparseAll : Batch := ((sparse00 ++ sparse01) ++ (sparse02 ++ (sparse03 ++ sparse04)))

theorem sparseAllOk : safe .one sparseAll=true :=
  (plus (plus sparse00Ok sparse01Ok) (plus sparse02Ok (plus sparse03Ok sparse04Ok)))

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.sparseAllOk
