import Terminal56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {p q a b t i j : ℕ} {P : ℕ → Prop}

def A (n : ℕ) : Prop := n=2 ∨ n=3 ∨ (4≤n ∧ (n%5=0 ∨ n%5=2))

def B (n : ℕ) : Prop := n=2 ∨ n=3 ∨ n=5 ∨ (6≤n ∧ n%3=1)

def F (n : ℕ) : Prop := n=2 ∨ n=3 ∨ n=5 ∨ n=7

lemma F_A {n : ℕ} (h : F n) : A n := by unfold F at h;unfold A;omega
lemma F_B {n : ℕ} (h : F n) : B n := by unfold F at h;unfold B;omega

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.F_A
#print axioms Goldbach18.Port56Tail.F_B
