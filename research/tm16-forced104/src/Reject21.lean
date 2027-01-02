import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate21 : Cluster t21 := by unfold Cluster;decide +kernel

theorem deny21 : Impossible t21 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t21,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t21.cert"

theorem forbid21 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t21 m q := exclude separate21 deny21 hole

end Cut104
#print axioms Cut104.forbid21
