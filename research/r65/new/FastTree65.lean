import FastSet00x65
import FastSet01x65
import FastSet02x65
import FastSet03x65
import FastSet04x65
import FastSet05x65
import FastSet06x65
import FastSet07x65
import FastSet08x65
import FastSet09x65
import FastSet10x65
import FastSet11x65
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 33000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

def fastTree : Tree := (.both (.both (.both fastSet00 (.both fastSet01 fastSet02)) (.both fastSet03 (.both fastSet04 fastSet05))) (.both (.both fastSet06 (.both fastSet07 fastSet08)) (.both fastSet09 (.both fastSet10 fastSet11))))

theorem fastTreeOK : test .fast fastTree=true :=
  (combine (combine (combine fastSet00OK (combine fastSet01OK fastSet02OK)) (combine fastSet03OK (combine fastSet04OK fastSet05OK))) (combine (combine fastSet06OK (combine fastSet07OK fastSet08OK)) (combine fastSet09OK (combine fastSet10OK fastSet11OK))))

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.fastTreeOK
