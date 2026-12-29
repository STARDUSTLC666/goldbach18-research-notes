import BlockReader
set_option autoImplicit false
set_option maxHeartbeats 900000000
set_option maxRecDepth 125000
namespace Block17
theorem noExtension (p : Counter) (a : Base p) : False := by
  check162 p a "cut6.cert"
end Block17
#print axioms Block17.noExtension
