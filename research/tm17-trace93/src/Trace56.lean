import TraceReplay
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
namespace TM17.Trace93
theorem proof56 (p : Counter) (a : Base p 56) : False := by
  replay_trace p a 56 "m56.cert"
end TM17.Trace93
#print axioms TM17.Trace93.proof56
