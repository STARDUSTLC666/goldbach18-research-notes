import MotionExclude
import Observations
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separate30 : Cluster t30 := by unfold Cluster;decide +kernel

theorem deny30 : Impossible t30 := by
  intro m q co inj surj hole base
  let p : Counter := ⟨t30,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkMotion p a "t30.cert"

theorem forbid30 (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    ¬ Consistent t30 m q := exclude separate30 deny30 hole

end Cut104
#print axioms Cut104.forbid30
