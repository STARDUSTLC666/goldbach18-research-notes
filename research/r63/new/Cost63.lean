import Net63
/-! Counting by successive intersections of neighborhood masks. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace Goldbach18.Graph63
open Finset Masks61

def forceNat (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | i+1 => f (i+1)

lemma forceNat_eq (n : ℕ) (f : ℕ → ℕ) : forceNat n f = f n := by
  cases n <;> rfl

def bits (M : List Digit) (r : ℕ) := M.countP fun m => r.testBit m.val

def countL (A : Net) (L M : List Digit) (u v : ℕ) :=
  (L.map fun l =>
    if u.testBit l.val then forceNat (v &&& A.lm l) (bits M) else 0).sum

def countK (A : Net) (K L M : List Digit) (x y z : ℕ) :=
  (K.map fun k =>
    if x.testBit k.val then forceNat (y &&& A.kl k) fun u =>
      forceNat (z &&& A.km k) (countL A L M u)
    else 0).sum

def cost (A : Net) (G K L M : List Digit) :=
  (G.map fun g => countK A K L M (A.gk g) (A.gl g) (A.gm g)).sum

theorem bits_eq (M : List Digit) (r : ℕ) :
    (M.filter fun m => r.testBit m.val).length = bits M r := by
  rw [bits,List.countP_eq_length_filter]

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.bits_eq
