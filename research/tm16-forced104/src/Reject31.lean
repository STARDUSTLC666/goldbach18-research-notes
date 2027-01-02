import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate31 : Cluster t31 := by unfold Cluster;decide +kernel

theorem deny31 : Impossible t31 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t31,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t31.cert"

theorem forbid31 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t31 m q := exclude separate31 deny31 hole

end Cut104
#print axioms Cut104.forbid31
