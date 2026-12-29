import TowerBoot
/-! The second phase. F, G, H and I double the final block.
J, K, L and M repeat the operation once per cell of the middle block.
There is no bound on the block lengths in these proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Tower
variable {x y g z : ℕ} {l : Bits}

def work (y z : ℕ) (l : Bits) := L (k:=17) 5 (one y l) (false::one z [])

/-- Transfer one cell to two cells, moving the delimiter one place left. -/
theorem twoCells (y z : ℕ) (l : Bits) :
    Go program (2*z+5) (work (y+1) z l) (work y (z+2) l) := by
  have a : Go program 2 (work (y+1) z l) (R 7 (true::false::one y l) (one z [])) := rfl
  have b := Go.sweepR (show act program 7 true=some (true,true,7) from rfl)
    z (true::false::one y l) []
  rw [rep_push] at b
  have c : Go program 1 (R 7 (one (z+1) (false::one y l)) [])
      (L 8 (one (z+1) (false::one y l)) [true]) := rfl
  have d := Go.sweepL (show act program 8 true=some (true,false,8) from rfl)
    (z+1) (false::one y l) [true]
  rw [rep_push] at d
  have e : Go program 1 (L 8 (false::one y l) (one (z+2) [])) (work y (z+2) l) := rfl
  exact ((((a.plus b).plus c).plus d).plus e).time (by omega)

def doubledTime (y z : ℕ) := y*(2*z+2*y+3)

theorem doubled (y z : ℕ) (l : Bits) :
    Go program (doubledTime y z) (work y z l) (work 0 (z+2*y) l) := by
  induction y generalizing z with
  | zero =>
    simp only [doubledTime,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    rfl
  | succ y ih =>
    rw [show z+2*(y+1)=z+2+2*y by omega]
    apply ((twoCells y z l).plus (ih (z+2))).time
    simp only [doubledTime,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

/-- x+1 ones remain in the middle block. Its right neighbor is a gap
of length g+1. The left context l lies beyond its left delimiter. -/
def powerIn (x g y : ℕ) (l : Bits) := work y 0 (zero (g+1) (one (x+1) (false::l)))

def powerCheck (x g y : ℕ) (l : Bits) :=
  L (k:=17) 10 (one x (false::l)) (zero (g+3) (one y []))

def countTime (g y : ℕ) := doubledTime y 0 + g + 2

theorem countDown (x g y : ℕ) (l : Bits) :
    Go program (countTime g y) (powerIn x g y l) (powerCheck x g (2*y) l) := by
  let w := one (x+1) (false::l)
  have a := doubled y 0 (zero (g+1) w)
  rw [Nat.zero_add] at a
  have b : Go program 1 (work 0 (2*y) (zero (g+1) w))
      (L 9 (zero g w) (zero 2 (one (2*y) []))) := rfl
  have c := Go.sweepL (show act program 9 false=some (false,false,9) from rfl)
    g w (zero 2 (one (2*y) []))
  unfold zero at c
  rw [rep_add] at c
  have d : Go program 1 (L 9 w (zero (g+2) (one (2*y) []))) (powerCheck x g (2*y) l) := rfl
  exact (((a.plus b).plus c).plus d).time (by unfold countTime;omega)

theorem again (x g : ℕ) (hy : 0<y) (l : Bits) :
    Go program (g+y+5) (powerCheck (x+1) g y l) (powerIn x (g+2) y l) := by
  obtain ⟨v,rfl⟩ : ∃ v,y=v+1 := ⟨y-1,by omega⟩
  let w := one (x+1) (false::l)
  have a : Go program 1 (powerCheck (x+1) g (v+1) l)
      (R 11 w (zero (g+3) (one (v+1) []))) := rfl
  have b := Go.sweepR (show act program 11 false=some (false,true,11) from rfl)
    (g+3) w (one (v+1) [])
  let z := zero (g+3) w
  have c : Go program 1 (R 11 z (one (v+1) [])) (R 12 (true::z) (one v [])) := rfl
  have d := Go.sweepR (show act program 12 true=some (true,true,12) from rfl) v (true::z) []
  rw [rep_push] at d
  have e : Go program 1 (R 12 (one (v+1) z) []) (powerIn x (g+2) (v+1) l) := rfl
  exact ((((a.plus b).plus c).plus d).plus e).time (by omega)

def powerTime : ℕ → ℕ → ℕ → ℕ
  | 0,g,y => countTime g y
  | x+1,g,y => countTime g y + (g+2*y+5) + powerTime x (g+2) (2*y)

theorem power (x g : ℕ) (hy : 0<y) (l : Bits) :
    Go program (powerTime x g y) (powerIn x g y l)
      (powerCheck 0 (g+2*x) (2^(x+1)*y) l) := by
  induction x generalizing g y with
  | zero =>
    rw [powerTime,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.pow_one]
    exact countDown _ _ _ _
  | succ x ih =>
    have h := ih (g+2) (y:=2*y) (by omega)
    rw [show g+2+2*x=g+2*(x+1) by omega,
      ←Nat.mul_assoc,←Nat.pow_succ] at h
    rw [powerTime]
    exact ((countDown _ _ _ _).plus (again x g (by omega) _)).plus h

/-- The final doubling alone already pays this quadratic lower bound. -/
theorem powerBound (x g y : ℕ) :
    (2^(x+1)*y)*(2^(x+1)*y)+3*(2^(x+1)*y) ≤ 2*powerTime x g y := by
  induction x generalizing g y with
  | zero =>
    simp only [Nat.zero_add,Nat.pow_one,powerTime,countTime,doubledTime,Nat.mul_zero,
      Nat.zero_add,Nat.mul_add,Nat.mul_assoc]
    rw [show y*(2*y)=2*(y*y) by rw [Nat.mul_left_comm],Nat.mul_comm y 3]
    omega
  | succ x ih =>
    have h := ih (g+2) (2*y)
    rw [←Nat.mul_assoc (2^(x+1)),←Nat.pow_succ] at h
    rw [powerTime]
    exact h.trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))

end TM17.Tower
#print axioms TM17.Tower.doubled
#print axioms TM17.Tower.power
#print axioms TM17.Tower.powerBound
