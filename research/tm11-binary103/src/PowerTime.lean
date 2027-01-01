import PowerStep
/-! Exact positive and negative cases, including a closed clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port

def T : ℕ → ℕ
  | 0 => 8
  | k+1 => Oclock (2^k) + 2 + T k

theorem rejection (n t : ℕ) (r : Bits) (h : Stops (step power) (sample n r) t) :
    ∃ k : ℕ, n+1=2^k := by
  induction n using Nat.strong_induction_on generalizing t r with
  | ind n ih =>
    by_cases e : n=0
    · exact ⟨0,by simp [e]⟩
    by_cases d : n%2=1
    · obtain ⟨j,rfl⟩ : ∃ j, n=2*j+1 := ⟨n/2,by omega⟩
      obtain ⟨k,a⟩ := ih j (by omega) _ _ (stop_split (halfLen j r) h).2
      exact ⟨k+1,by rw [pow_succ,←a];omega⟩
    · obtain ⟨j,rfl⟩ : ∃ j, n=2*(j+1) := ⟨n/2-1,by omega⟩
      exact False.elim (noOdd j r t h)

theorem acceptance (k n : ℕ) (e : n+1=2^k) (r : Bits) :
    Stops (step power) (sample n r) (T k) := by
  induction k generalizing n r with
  | zero =>
    rw [pow_zero] at e
    rw [show n=0 by omega]
    exact stopOne r
  | succ k ih =>
    rw [pow_succ] at e
    obtain ⟨j,eq⟩ : ∃ j : ℕ, 2^k=j+1 := ⟨2^k-1,by have := Nat.two_pow_pos k;omega⟩
    rw [eq] at e
    rw [show n=2*j+1 by omega,T,eq]
    exact stop_join (halfLen j r) (ih j eq.symm _)

theorem exactTime (n t : ℕ) (r : Bits) :
    Stops (step power) (sample n r) t ↔ ∃ k : ℕ, n+1=2^k ∧ t=T k := by
  constructor
  · intro h
    obtain ⟨k,a⟩ := rejection n t r h
    have u := acceptance k n a r
    refine ⟨k,a,?_⟩
    have g := h.choose_spec.1
    have v := u.choose_spec.1
    exact Nat.le_antisymm (stop_split g u).1 (stop_split v h).1
  · rintro ⟨k,a,rfl⟩
    exact acceptance k n a r

theorem multiple (n : ℕ) : 3 * Oclock n = 4*n^3+21*n^2+26*n+3 := by
  have h : 3 ∣ 4*n^3+21*n^2+26*n+3 := by
    induction n with
    | zero => exact ⟨1,rfl⟩
    | succ n ih =>
      obtain ⟨m,e⟩ := ih
      refine ⟨m+4*n^2+18*n+17,?_⟩
      calc
        _ = (4*n^3+21*n^2+26*n+3) + 3*(4*n^2+18*n+17) := by ring
        _ = _ := by rw [e];ring
  exact Nat.mul_div_cancel' h

theorem closedClock (k : ℕ) :
    21*T k + 67 = 4*(2^k)^3 + 49*(2^k)^2 + 182*(2^k) + 63*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [T,pow_succ]
    calc
      _ = 7*(3*Oclock (2^k)) + 42 + (21*T k+67) := by ring
      _ = _ := by rw [multiple,ih];ring

end TM103.Half
#print axioms TM103.Half.exactTime
#print axioms TM103.Half.closedClock
