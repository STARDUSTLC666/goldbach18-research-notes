import TraceReplay
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
namespace TM17.Trace93
theorem proof52 (p : Counter) (a : Base p 52) : False := by
  replay_trace p a 52 "m52.cert"
end TM17.Trace93
#print axioms TM17.Trace93.proof52
