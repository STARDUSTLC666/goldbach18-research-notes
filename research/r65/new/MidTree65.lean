import MidSet00x65
import MidSet01x65
import MidSet02x65
import MidSet03x65
import MidSet04x65
import MidSet05x65
import MidSet06x65
import MidSet07x65
import MidSet08x65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def midTree : Tree := (.both (.both (.both midSet00 midSet01) (.both midSet02 midSet03)) (.both (.both midSet04 midSet05) (.both midSet06 (.both midSet07 midSet08))))

theorem midTreeOK : test .mid midTree=true :=
  (combine (combine (combine midSet00OK midSet01OK) (combine midSet02OK midSet03OK)) (combine (combine midSet04OK midSet05OK) (combine midSet06OK (combine midSet07OK midSet08OK))))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.midTreeOK
