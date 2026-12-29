import TowerDouble
/-! Reading the sparse count from the right. A single isolated one starts
another exponentiation. Two adjacent ones reach the missing O1 action. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Tower

def stage (k a x : ℕ) := powerIn x 0 1 (zero a (true::tokens k))
def inspect (k d y : ℕ) := L (k:=17) 14 (tokens k) (zero d (one y []))

theorem enter (k : ℕ) : Go program 2 (gateway k) (stage k 1 0) := rfl

theorem inspectNext (k a g y : ℕ) :
    Go program (a+2) (powerCheck 0 g y (zero a (true::tokens k)))
      (inspect k (a+g+5) y) := by
  let w := true::tokens k
  have b : Go program 1 (powerCheck 0 g y (zero a w))
      (L 13 (zero a w) (zero (g+4) (one y []))) := rfl
  have c := Go.sweepL (show act program 13 false=some (false,false,13) from rfl)
    a w (zero (g+4) (one y []))
  unfold zero at c
  rw [rep_add,show a+(g+4)=a+g+4 by omega] at c
  have d : Go program 1 (L 13 w (zero (a+g+4) (one y []))) (inspect k (a+g+5) y) := rfl
  exact ((b.plus c).plus d).time (by omega)

def gap (a x : ℕ) := a+2*x+5

theorem exponent (k a x : ℕ) :
    Go program (powerTime x 0 1+(a+2)) (stage k a x)
      (inspect k (gap a x) (2^(x+1))) := by
  have g := power x 0 (by decide : 0<1) (zero a (true::tokens k))
  rw [Nat.zero_add,Nat.mul_one] at g
  exact g.plus (inspectNext k a (2*x) _)

/-- O0, P and Q find the preceding output. E0 writes a fresh one. -/
theorem restart (k d x : ℕ) :
    Go program (d+(x+1)+4) (inspect (k+1) d (x+1)) (stage k (d+1) x) := by
  let w := true::tokens k
  have a : Go program 1 (inspect (k+1) d (x+1))
      (R 15 (zero 2 w) (zero d (one (x+1) []))) := rfl
  have b := Go.sweepR (show act program 15 false=some (false,true,15) from rfl)
    d (zero 2 w) (one (x+1) [])
  unfold zero at b
  rw [rep_add] at b
  let z := zero (d+2) w
  have c : Go program 1 (R 15 z (one (x+1) [])) (R 16 (true::z) (one x [])) := rfl
  have h := Go.sweepR (show act program 16 true=some (true,true,16) from rfl)
    x (true::z) []
  rw [rep_push] at h
  have e : Go program 3 (R 16 (one (x+1) z) []) (stage k (d+1) x) := rfl
  exact ((((a.plus b).plus c).plus h).plus e).time (by omega)

theorem done (d y : ℕ) : step program (view (inspect 0 d y))=none := rfl

def climb : ℕ → ℕ → ℕ
  | 0,n => n
  | k+1,n => climb k (2^n)

def height (k : ℕ) := climb k 1

theorem up (k n : ℕ) : climb (k+1) n=2^climb k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (2^n)

theorem heightZero : height 0=1 := rfl
theorem heightSucc (k : ℕ) : height (k+1)=2^height k := up k 1

def elapsed : ℕ → ℕ → ℕ → ℕ
  | 0,a,x => powerTime x 0 1 + (a+2)
  | k+1,a,x => powerTime x 0 1 + (a+2) + (gap a x + 2^(x+1)+4) +
      elapsed k (gap a x+1) (2^(x+1)-1)

def finalGap : ℕ → ℕ → ℕ → ℕ
  | 0,a,x => gap a x
  | k+1,a,x => finalGap k (gap a x+1) (2^(x+1)-1)

theorem stack (k a x : ℕ) :
    Go program (elapsed k a x) (stage k a x)
      (inspect 0 (finalGap k a x) (climb (k+1) (x+1))) := by
  induction k generalizing a x with
  | zero => exact exponent 0 a x
  | succ k ih =>
    let z := 2^(x+1)-1
    have e : z+1=2^(x+1) := by
      have pos : 0<2^(x+1) := Nat.pow_pos (by decide)
      unfold z
      omega
    have b := restart k (gap a x) z
    rw [e] at b
    have c := ih (gap a x+1) z
    rw [e] at c
    rw [elapsed,finalGap,climb]
    exact ((exponent (k+1) a x).plus b).plus c

theorem stackBound (k a x : ℕ) :
    let h := climb (k+1) (x+1)
    h*h+3*h ≤ 2*elapsed k a x := by
  induction k generalizing a x with
  | zero =>
    have g := powerBound x 0 1
    rw [Nat.mul_one] at g
    exact g.trans (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
  | succ k ih =>
    let z := 2^(x+1)-1
    have e : z+1=2^(x+1) := by
      have pos : 0<2^(x+1) := Nat.pow_pos (by decide)
      unfold z
      omega
    have c := ih (gap a x+1) z
    rw [e] at c
    rw [elapsed,climb]
    exact c.trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))

end TM17.Tower
#print axioms TM17.Tower.enter
#print axioms TM17.Tower.exponent
#print axioms TM17.Tower.restart
#print axioms TM17.Tower.heightSucc
#print axioms TM17.Tower.stack
#print axioms TM17.Tower.stackBound
