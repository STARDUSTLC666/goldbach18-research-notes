import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate10 : Cluster t10 := by unfold Cluster;decide +kernel

theorem deny10 : Impossible t10 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t10,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t10.cert"

theorem forbid10 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t10 m q := exclude separate10 deny10 hole

end Cut104
#print axioms Cut104.forbid10
