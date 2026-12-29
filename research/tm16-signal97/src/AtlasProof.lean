import AtlasReplay
set_option autoImplicit false
set_option maxHeartbeats 210000000
set_option maxRecDepth 125000
namespace TM17.Atlas
theorem exhausted (p : Counter) (a : Base p) : False := by
  replay_family p a "family.cert"
end TM17.Atlas
#print axioms TM17.Atlas.exhausted
