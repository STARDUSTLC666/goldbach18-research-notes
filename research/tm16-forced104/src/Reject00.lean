import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate00 : Cluster t00 := by unfold Cluster;decide +kernel

theorem deny00 : Impossible t00 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t00,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t00.cert"

theorem forbid00 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t00 m q := exclude separate00 deny00 hole

end Cut104
#print axioms Cut104.forbid00
