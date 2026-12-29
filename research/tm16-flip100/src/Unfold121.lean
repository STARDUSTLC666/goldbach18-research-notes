import Reader121
set_option autoImplicit false
set_option maxHeartbeats 3900000000
set_option maxRecDepth 125000
namespace Cut16
theorem noExtension (p : Counter) (a : Base p) : False := by
  check121 p a "short.cert"
end Cut16
#print axioms Cut16.noExtension
