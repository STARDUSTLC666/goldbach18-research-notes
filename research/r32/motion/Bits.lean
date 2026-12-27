import Mathlib.Data.Nat.Prime.Basic
set_option autoImplicit false
namespace OddCert
def ones (b : ℕ) : ℕ := (1 <<< b) - 1
def geom (p b : ℕ) : ℕ := ones ((b/p+1)*p) / ones p
def start (s p : ℕ) : ℕ := if s = 0 then p/2 + p else (p/2 + p - s%p)%p
def marks (s b : ℕ) : List ℕ → ℕ
 | [] => if s = 0 then 1 else 0
 | p :: ps => ((geom p b) <<< start s p) ||| marks s b ps
def odds (s b : ℕ) (ps : List ℕ) : ℕ := ones b ^^^ (ones b &&& marks s b ps)
def spread (x : ℕ) : List ℕ → ℕ
 | [] => 0
 | p :: ps => (x <<< (p/2+1)) ||| spread x ps
def checked (ps ts : List ℕ) (s b lo : ℕ) : Bool :=
 ((spread (odds s b ps) ts ||| ones lo) &&& ones b) == ones b
end OddCert
