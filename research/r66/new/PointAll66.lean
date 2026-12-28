import Point00x66
import Point01x66
import Point02x66
import Point03x66
import Point04x66
import Point05x66
import Point06x66
import Point07x66
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Sets66
open Masks61 RMask64

def pointAll : Batch := (((point00 ++ point01) ++ (point02 ++ point03)) ++ ((point04 ++ point05) ++ (point06 ++ point07)))

theorem pointAllOk : safe .one pointAll=true :=
  (plus (plus (plus point00Ok point01Ok) (plus point02Ok point03Ok)) (plus (plus point04Ok point05Ok) (plus point06Ok point07Ok)))

end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.pointAllOk
