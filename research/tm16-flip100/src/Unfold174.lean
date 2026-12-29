import ReadTree
set_option autoImplicit false
set_option maxHeartbeats 900000000
set_option maxRecDepth 125000
namespace FlipBound
theorem noExtension (p : Counter) (a : Base p) : False := by
  check174 p a "proof.cert"
end FlipBound
#print axioms FlipBound.noExtension
