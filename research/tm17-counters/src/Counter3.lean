import OddClock
/-! R91. Blank-tape enumeration of all ordered pairs of positive integers
with a three-state binary Turing machine. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Counter3

def table : Machine 3
  | 0 => (some (true,false,1),some (true,true,0))
  | 1 => (some (true,true,0),some (false,false,2))
  | _ => (some (false,true,1),some (true,true,0))

def point (p q : ℕ) : Tape 3 := ⟨0,one p [false],false,one q []⟩

theorem boot : run table (blank 0) 6 = some (view (point 1 1)) := by
  let init : Tape 3 := ⟨0,[false,false],false,[false]⟩
  have e : view init=blank 0 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => change [false][n]?.getD false=false; cases n <;> simp
    | negSucc j =>
      cases j with
      | zero => rfl
      | succ j => change [false][j]?.getD false=false; cases j <;> simp
  rw [←e]
  exact iterate_sound (show Go table 6 init (point 1 1) from rfl)

/-- One step within a row. The right suffix can be empty. -/
theorem shift (p q : ℕ) : Go table 3 (point (p+2) q) (point (p+1) (q+1)) := rfl

theorem many (p q m : ℕ) :
    Go table (3*m) (point (p+m+1) q) (point (p+1) (q+m)) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih =>
    rw [show q+(m+1)=q+1+m by omega]
    exact ((shift (p+m) q).plus (ih (q+1))).time (by omega)

def edge (q : ℕ) : Tape 3 := ⟨0,[true,false],false,one q [false]⟩
theorem pad (q : ℕ) : view (edge q)=view (point 1 q) := by
  have same (i : ℕ) : (one q [false])[i]?.getD false=(one q [])[i]?.getD false := by
    induction q generalizing i with
    | zero => cases i <;> simp [one,rep_zero]
    | succ q ih =>
      cases i with
      | zero => rfl
      | succ j => exact ih j
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ j => exact same j

/-- The first four steps join the fields. The A1 sweep reaches the
fresh cell of the next row. -/
theorem grow (q : ℕ) : Go table (q+5) (edge q) (point (q+2) 0) := by
  have a : Go table 4 (edge q) (R 0 [true,false] (one (q+1) [false])) := rfl
  have b := Go.sweepR (show act table 0 true=some (true,true,0) from rfl)
    (q+1) [true,false] [false]
  rw [rep_push] at b
  exact (a.plus b).time (by omega)

theorem next (q : ℕ) : run table (view (point 1 q)) (q+8) =
    some (view (point (q+1) 1)) := by
  rw [←pad]
  exact iterate_sound ((grow q).plus (shift q 0))

def row : ℕ → ℕ
  | 0 => 6
  | m+1 => row m + 3*m + (m+1+8)

def time (a b : ℕ) := row (a+b) + 3*b

theorem beginRow (m : ℕ) :
    run table (blank 0) (row m)=some (view (point (m+1) 1)) := by
  induction m with
  | zero => exact boot
  | succ m ih =>
    have visit := many 0 1 m
    rw [Nat.zero_add, Nat.add_comm 1 m] at visit
    rw [row,run_add,run_add,ih,Option.bind_some,iterate_sound visit]
    exact next (m+1)

/-- Every positive pair, at a prescribed time. -/
theorem visit (a b : ℕ) :
    run table (blank 0) (time a b) = some (view (point (a+1) (b+1))) := by
  have v := many a 1 b
  rw [Nat.add_comm 1 b] at v
  rw [time,run_add,beginRow]
  exact iterate_sound v

theorem oddNext (q : ℕ) : run table (view (point 1 q)) (5*q+17) =
    some (view (point (q+2) 1)) := by
  have v := many 0 1 q
  rw [Nat.zero_add,Nat.add_comm 1 q] at v
  rw [show 5*q+17=q+8+3*q+(q+1+8) by omega,run_add,run_add,next,Option.bind_some,
      iterate_sound v]
  exact next (q+1)

def cost : OddClock.Cost := ⟨6, fun _ _ => 6, fun b => 5*(2*b+1)+17⟩

theorem schedule : OddClock.Schedule table 0 cost (fun p q => view (point p q)) where
  boot := boot
  inner a b := iterate_sound (many (2*a) (2*b+1) 2)
  next b := oddNext (2*b+1)

theorem oddVisit (a b : ℕ) :
    run table (blank 0) (OddClock.atPair cost a b) = some (view (point (2*a+1) (2*b+1))) :=
  OddClock.visit schedule _ _

end TM17.Counter3
#print axioms TM17.Counter3.shift
#print axioms TM17.Counter3.next
#print axioms TM17.Counter3.visit
#print axioms TM17.Counter3.oddVisit
