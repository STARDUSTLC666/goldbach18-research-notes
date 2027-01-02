import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate11 : Cluster t11 := by unfold Cluster;decide +kernel

theorem deny11 : Impossible t11 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t11,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t11.cert"

theorem forbid11 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t11 m q := exclude separate11 deny11 hole

end Cut104
#print axioms Cut104.forbid11
