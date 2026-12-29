import HatchCore
/-! Binary counter on the fresh tape after the first successful pair,
or from the blank D state. Digits use odd offsets starting at +3. A carry
erases one auxiliary pair on each return step. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Hatch

def ctr (l r : Bits) : Tape 17 := dock l (false::false::r)
def zig : ℕ → Bits → Bits
  | 0,r => r
  | k+1,r => true::false::zig k r

theorem zig_push (k : ℕ) (r : Bits) : zig k (true::false::r) = zig (k+1) r := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (List.cons true) (congrArg (List.cons false) ih)

theorem outScan (k : ℕ) (l r : Bits) :
    Go machine (2*k) (R 14 l (zig k r)) (R 14 (zig k l) r) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have a : Go machine 2 (R 14 l (zig (k+1) r)) (R 14 (true::false::l) (zig k r)) := rfl
    have b := a.plus (ih _)
    rw [zig_push] at b
    exact b.time (by omega)

theorem outPath (k : ℕ) (l r : Bits) :
    Go machine (3+2*k) (ctr l (zig k r)) (R 14 (zig (k+1) (false::l)) r) := by
  have a : Go machine 3 (ctr l (zig k r)) (R 14 (true::false::false::l) (zig k r)) := rfl
  have b := a.plus (outScan k _ _)
  rw [zig_push] at b
  exact b

theorem inScan (k : ℕ) (l r : Bits) :
    Go machine (4*k) (L 3 (zig k l) r) (L 3 l (zero (2*k) r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have a : Go machine 4 (L 3 (zig (k+1) l) r) (L 3 (zig k l) (false::false::r)) := rfl
    have b := a.plus (ih _)
    unfold zero at b
    rw [rep_push,rep_push,show 2*k+1+1=2*(k+1) by omega] at b
    exact b.time (by omega)

theorem carry (k : ℕ) (l r : Bits) :
    Go machine (6*(k+1)) (ctr l (zig k (false::r))) (ctr l (zero (2*k) (true::r))) := by
  have a := outPath k l (false::r)
  have b : Go machine 3 (R 14 (zig (k+1) (false::l)) (false::r))
      (L 3 (zig k (false::l)) (false::false::true::r)) := rfl
  have path := (a.plus b).plus (inScan k _ _)
  unfold zero at path
  rw [rep_push,rep_push] at path
  exact path.time (by omega)

def fillTime : ℕ → ℕ
  | 0 => 0
  | k+1 => fillTime k + 6*(k+1) + fillTime k

theorem fillExact (k : ℕ) : fillTime k+6*k+12=12*2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fillTime,Nat.pow_succ]
    omega

theorem fill (k : ℕ) (l r : Bits) :
    Go machine (fillTime k) (ctr l (zero (2*k) r)) (ctr l (zig k r)) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have path := ((ih (false::false::r)).plus (carry k _ _)).plus (ih (true::false::r))
    unfold zero at path
    rw [rep_push,rep_push,zig_push,show 2*k+1+1=2*(k+1) by omega] at path
    exact path

end TM17.Hatch
#print axioms TM17.Hatch.carry
#print axioms TM17.Hatch.fill
#print axioms TM17.Hatch.fillExact
