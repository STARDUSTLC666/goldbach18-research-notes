import WheelBase
/-! The four stride-three cases reduce to the counter with divisor one.
Each wrap transfers one cell to the right block. The last two steps
write 01 and enter Q on the next blank. -/
set_option autoImplicit false
namespace TM17.Recover.Wheel
open Split (counter)

/-- Time from the counter phase with s ones at right and i ones left. -/
def cost3 (s i : ℕ) : ℕ := ((2*s + 8)*i + i*i) + (s+i+5)

theorem finishThree (a : Slot) (s i : ℕ) (l : Bits) :
    Go (table a) (cost3 s i) (counter 0 0 s i l []) (wheel (s+i+2) l) := by
  induction i generalizing s with
  | zero =>
    have x := found a 0 s l []
    have y : Go (table a) 2 (gate (0+s+1) 0 l []) (wheel (s+0+2) l) := by
      rw [Nat.zero_add]
      rfl
    exact (x.plus y).time (by simp [cost3])
  | succ i ih =>
    have x := (wrap a 0 s i l []).plus (ih (s+1))
    rw [show s+1+i+2=s+i.succ+2 by omega] at x
    apply x.time
    unfold cost3
    simp only [Nat.mul_succ,Nat.succ_mul,Nat.add_mul]
    omega

theorem three0LG {n : ℕ} (hn : 1≤n) (l : Bits) :
    Run1 (table (some (false,false,6))) (wheel n l) (wheel (n+3) l) := by
  obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
  cases i with
  | zero => exact ⟨11,by decide,rfl⟩
  | succ j =>
    let a : Slot := some (false,false,6)
    have g : Go (table a) 17 (wheel (j.succ+1) l) (counter 0 0 3 j l []) := by rfl
    have x := g.plus (finishThree a 3 j l)
    rw [show 3+j+2=j.succ+1+3 by omega] at x
    exact Run1.ofGo (by omega) x

theorem three0LK {n : ℕ} (hn : 1≤n) (l : Bits) :
    Run1 (table (some (false,false,10))) (wheel n l) (wheel (n+3) l) := by
  obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
  let a : Slot := some (false,false,10)
  have g : Go (table a) 8 (wheel (i+1) l) (counter 0 0 2 i l []) := by rfl
  have x := g.plus (finishThree a 2 i l)
  rw [show 2+i+2=i+1+3 by omega] at x
  exact Run1.ofGo (by omega) x

theorem three0RB {n : ℕ} (hn : 1≤n) (l : Bits) :
    Run1 (table (some (false,true,1))) (wheel n l) (wheel (n+3) l) := by
  obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
  let a : Slot := some (false,true,1)
  have g : Go (table a) 6 (wheel (i+1) l) (counter 0 0 2 i l []) := by rfl
  have x := g.plus (finishThree a 2 i l)
  rw [show 2+i+2=i+1+3 by omega] at x
  exact Run1.ofGo (by omega) x

theorem three1LM {n : ℕ} (hn : 1≤n) (l : Bits) :
    Run1 (table (some (true,false,12))) (wheel n l) (wheel (n+3) l) := by
  obtain ⟨i,rfl⟩ : ∃ i, n=i+1 := ⟨n-1,by omega⟩
  let a : Slot := some (true,false,12)
  have g : Go (table a) 8 (wheel (i+1) l) (counter 0 0 2 i l []) := by rfl
  have x := g.plus (finishThree a 2 i l)
  rw [show 2+i+2=i+1+3 by omega] at x
  exact Run1.ofGo (by omega) x

end TM17.Recover.Wheel
#print axioms TM17.Recover.Wheel.finishThree
#print axioms TM17.Recover.Wheel.three0LG
#print axioms TM17.Recover.Wheel.three0LK
#print axioms TM17.Recover.Wheel.three0RB
#print axioms TM17.Recover.Wheel.three1LM
