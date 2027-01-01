import Reader201
set_option autoImplicit false
set_option maxHeartbeats 3900000000
set_option maxRecDepth 125000
namespace QuickCut
theorem noExtension (p : Counter) (a : Base p) : False := by
  check201 p a "proof.cert"
end QuickCut
#print axioms QuickCut.noExtension
