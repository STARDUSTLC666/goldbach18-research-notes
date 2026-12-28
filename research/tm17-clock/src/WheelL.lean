import WheelBase
/-! Exact lengths for the two Q0 moves into L. The inner loop is the
zero-divisor-index case of the existing counting sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Recover.Wheel
open Split (counter)

private theorem eatL (q0 : Slot) (n s : ℕ) (l : Bits) :
    Go (table q0) (n*n+2*s*n+8*n) (counter 0 0 s n l [])
      (counter 0 0 (s+n) 0 l []) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact Go.refl _ _
  | succ n ih =>
    have g := (wrap q0 0 s n l []).plus (ih (s+1))
    rw [show s+1+n=s+n.succ by omega] at g
    apply g.time
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

private theorem endL (q0 : Slot) (n s : ℕ) (l : Bits) :
    Go (table q0) (n*n+2*s*n+8*n+(s+n+3)+2)
      (counter 0 0 s n l []) (wheel (s+n+2) l) := by
  have old := found q0 0 (s+n) l []
  rw [Nat.zero_add] at old
  have endStep : Go (table q0) 2 (gate (s+n+1) 0 l [])
      (wheel (s+n+2) l) := by rfl
  exact ((eatL q0 n s l).plus old).plus endStep

theorem zeroLLTime {n : ℕ} (hn : 1≤n) (l : Bits) :
    Go (table (some (false,false,11))) (n*n+13*n+6) (wheel n l) (wheel (n+4) l) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have first : Go (table (some (false,false,11))) 12
      (wheel (m+1) l) (counter 0 0 3 m l []) := by rfl
  have g := first.plus (endL _ m 3 l)
  rw [show 3+m+2=m+1+4 by omega] at g
  apply g.time
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

theorem oneLLTime {n : ℕ} (hn : 1≤n) (l : Bits) :
    Go (table (some (true,false,11))) (n*n+15*n+7) (wheel n l) (wheel (n+5) l) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have first : Go (table (some (true,false,11))) 14
      (wheel (m+1) l) (counter 0 0 4 m l []) := by rfl
  have g := first.plus (endL _ m 4 l)
  rw [show 4+m+2=m+1+5 by omega] at g
  apply g.time
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  omega

theorem zeroLL {n : ℕ} (hn : 1≤n) (l : Bits) :
    Run1 (table (some (false,false,11))) (wheel n l) (wheel (n+4) l) :=
  Run1.ofGo (by omega) (zeroLLTime hn l)

theorem oneLL {n : ℕ} (hn : 1≤n) (l : Bits) :
    Run1 (table (some (true,false,11))) (wheel n l) (wheel (n+5) l) :=
  Run1.ofGo (by omega) (oneLLTime hn l)

end TM17.Recover.Wheel
#print axioms TM17.Recover.Wheel.zeroLLTime
#print axioms TM17.Recover.Wheel.oneLLTime
#print axioms TM17.Recover.Wheel.zeroLL
#print axioms TM17.Recover.Wheel.oneLL
