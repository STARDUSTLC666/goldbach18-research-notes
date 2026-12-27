import Data
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000
namespace OddCert
theorem c0 : checked primes5000 primes1163 0 1000003 3 = true := by decide +kernel
theorem c999421 : checked primes5000 primes1163 999421 1000582 582 = true := by decide +kernel
theorem c1999421 : checked primes5000 primes1163 1999421 1000582 582 = true := by decide +kernel
theorem c2999421 : checked primes5000 primes1163 2999421 1000582 582 = true := by decide +kernel
theorem c3999421 : checked primes5000 primes1163 3999421 1000582 582 = true := by decide +kernel
end OddCert
