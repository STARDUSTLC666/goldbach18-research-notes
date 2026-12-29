import Replay
set_option autoImplicit false
set_option maxHeartbeats 210000000
set_option maxRecDepth 125000
namespace TM17.Bound16
theorem noExtension (p : Counter) (a : Base p) : False := by
  replay_trace p a "proof.cert"
end TM17.Bound16
#print axioms TM17.Bound16.noExtension
