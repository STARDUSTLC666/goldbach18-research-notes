import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate20 : Cluster t20 := by unfold Cluster;decide +kernel

theorem deny20 : Impossible t20 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t20,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t20.cert"

theorem forbid20 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t20 m q := exclude separate20 deny20 hole

end Cut104
#print axioms Cut104.forbid20
