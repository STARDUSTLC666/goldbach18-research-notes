import LiveReader
import SmallSamples
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separateC : Cluster firstC := by unfold Cluster;decide +kernel

theorem denyC : NoLive firstC := by
  intro m q co next inj surj hole base
  let p : Counter := ⟨firstC,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkLive p a next "firstC.cert"

theorem forbidC (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    Consistent firstC m q → ¬Live firstC m q := excludeLive separateC denyC hole

end Cut104
#print axioms Cut104.forbidC
