import LiveReader
import SmallSamples
set_option autoImplicit false
set_option maxHeartbeats 6000000000
set_option maxRecDepth 150000
namespace Cut104

theorem separateB : Cluster firstB := by unfold Cluster;decide +kernel

theorem denyB : NoLive firstB := by
  intro m q co next inj surj hole base
  let p : Counter := ⟨firstB,m,q,co,inj,surj,hole⟩
  have a : Base p := ⟨base⟩
  checkLive p a next "firstB.cert"

theorem forbidB (m : Machine 16) (q : Q) (hole : ∃ a b, m a b=none) :
    Consistent firstB m q → ¬Live firstB m q := excludeLive separateB denyB hole

end Cut104
#print axioms Cut104.forbidB
