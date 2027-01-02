import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate01 : Cluster t01 := by unfold Cluster;decide +kernel

theorem deny01 : Impossible t01 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t01,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t01.cert"

theorem forbid01 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t01 m q := exclude separate01 deny01 hole

end Cut104
#print axioms Cut104.forbid01
