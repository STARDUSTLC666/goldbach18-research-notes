import Tape68
/-! Number of odd primes strictly below an odd input. -/
set_option autoImplicit false
namespace TM17.Restart

def count : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k+3 => count (k+1) + (if Nat.Prime (k+1) then 1 else 0)

end TM17.Restart
