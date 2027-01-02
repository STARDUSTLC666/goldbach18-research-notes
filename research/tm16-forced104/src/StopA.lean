import LiveReader
import SmallSamples
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separateA : Cluster firstA := by unfold Cluster;decide +kernel

theorem denyA : NoLive firstA := by
  intro m q co next inj surj hole base
  let p : Counter := ⟨firstA,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkLive p a next "firstA.cert"

theorem forbidA (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    Consistent firstA m q → ¬Live firstA m q := excludeLive separateA denyA hole

end Cut104
#print axioms Cut104.forbidA
