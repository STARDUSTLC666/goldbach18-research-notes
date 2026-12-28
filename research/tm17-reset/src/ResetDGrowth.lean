import ResetDJoin
/-! # Unbounded growth after the actual 87-step boot

Each round inserts a copy of 111010 in front of the tail 11011.
The D sweep traverses the six cells in 38 steps. The P return costs
10 steps per block. The right end alternates between two tail forms.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.ResetD
variable (o : Slots)

def block (r : Bits) := true::true::true::false::true::false::r
def behind (l : Bits) := true::false::true::true::true::false::l

def words : ℕ → Bits → Bits
  | 0,r => r
  | m+1,r => block (words m r)

def revs : ℕ → Bits → Bits
  | 0,l => l
  | m+1,l => behind (revs m l)

theorem wordsPush (m : ℕ) (r : Bits) : words m (block r)=words (m+1) r := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg block ih

theorem revsPush (m : ℕ) (l : Bits) : revs m (behind l)=revs (m+1) l := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg behind ih

theorem readBlock (l r : Bits) :
    Go (table o) 38 (R 3 (false::l) (block r)) (R 3 (false::behind l) r) := by rfl

theorem backBlock (l r : Bits) :
    Go (table o) 10 (L 15 (false::behind l) r) (L 15 (false::l) (block r)) := by rfl

theorem east (m : ℕ) (l r : Bits) :
    Go (table o) (38*m) (R 3 (false::l) (words m r)) (R 3 (false::revs m l) r) := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    have tail := ih (behind l)
    rw [revsPush] at tail
    exact ((readBlock o l (words m r)).plus tail).time (by omega)

theorem west (m : ℕ) (l r : Bits) :
    Go (table o) (10*m) (L 15 (false::revs m l) r) (L 15 (false::l) (words m r)) := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih =>
    have tail := ih (block r)
    rw [wordsPush] at tail
    exact ((backBlock o (revs m l) r).plus tail).time (by omega)

def short : Bits := [true,true]
def long : Bits := [true,true,false,true,true]

theorem turnLong (l : Bits) :
    Go (table o) 51 (R 3 (false::l) long) (L 15 (false::l) (block short)) := by rfl

theorem turnShort (l : Bits) :
    Go (table o) 19 (R 3 (false::l) short) (L 15 (false::l) long) := by rfl

theorem turnLeft (r : Bits) :
    Go (table o) 3 (L 15 [false,false,false] r) (R 3 [false,false,false] r) := by rfl

def display (m : ℕ) (r : Bits) : Tape 17 :=
  R 3 [false,false,false] (words m r)

theorem atStart : Go (table o) 65 (pairZ 4 2 [] [false]) (display 1 long) := by rfl


theorem growLong (m : ℕ) :
    Go (table o) (48*m+54) (display m long) (display (m+1) short) := by
  let l := [false,false]
  have outward := east o m l long
  have back := west o m l (block short)
  rw [wordsPush] at back
  exact (((outward.plus (turnLong o _)).plus back).plus
    (turnLeft o (words (m+1) short))).time (by omega)

theorem growShort (m : ℕ) :
    Go (table o) (48*m+22) (display m short) (display m long) := by
  let l := [false,false]
  have outward := east o m l short
  have back := west o m l long
  exact (((outward.plus (turnShort o _)).plus back).plus
    (turnLeft o (words m long))).time (by omega)

theorem grow (m : ℕ) :
    Go (table o) (96*m+124) (display m long) (display (m+1) long) :=
  ((growLong o m).plus (growShort o (m+1))).time (by omega)

def clock : ℕ → ℕ
  | 0 => 65
  | i+1 => clock i+(96*(i+1)+124)

theorem clock_gt (m : ℕ) : m<clock m := by
  induction m with
  | zero => exact (by decide : 0<65)
  | succ m ih => rw [clock];omega

theorem atClock (m : ℕ) :
    run (table o) (pair 4 2) (clock m)=some (view (display (m+1) long)) := by
  induction m with
  | zero =>
    have h := iterate_sound (atStart o)
    rw [clock]
    rwa [viewPair (by decide : 1≤4) (by decide : 1≤2) allZero_nil
      (allZero_cons allZero_nil)] at h
  | succ m ih =>
    rw [clock,run_add,ih,Option.bind_some]
    exact iterate_sound (grow o (m+1))

theorem fromBlank (m : ℕ) :
    run (table o) (blank 3) (87+clock m)=some (view (display (m+1) long)) := by
  rw [run_add,boot]
  exact atClock o m

end TM17.ResetD
#print axioms TM17.ResetD.east
#print axioms TM17.ResetD.west
#print axioms TM17.ResetD.grow
#print axioms TM17.ResetD.atClock
#print axioms TM17.ResetD.fromBlank
