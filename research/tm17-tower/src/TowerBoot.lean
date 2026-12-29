import BlankMax
/-! Blank initialization for Tower17. The first five controls use the
mirrored Marxen–Buntrock five-state machine up to its former missing
instruction. Its output becomes a sparse unary counter. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Tower

def program : Machine 17
  | 0 => (some (true,false,1),some (true,true,2))
  | 1 => (some (true,false,2),some (true,false,1))
  | 2 => (some (true,false,3),some (false,true,4))
  | 3 => (some (true,true,0),some (true,true,3))
  | 4 => (some (true,true,12),some (false,true,0))
  | 5 => (some (false,false,9),some (false,true,6))
  | 6 => (some (true,true,7),some (true,true,7))
  | 7 => (some (true,false,8),some (true,true,7))
  | 8 => (some (false,false,5),some (true,false,8))
  | 9 => (some (false,false,9),some (false,false,10))
  | 10 => (some (false,false,13),some (true,true,11))
  | 11 => (some (false,true,11),some (true,true,12))
  | 12 => (some (false,false,5),some (true,true,12))
  | 13 => (some (false,false,13),some (false,false,14))
  | 14 => (some (false,true,15),none)
  | 15 => (some (false,true,15),some (true,true,16))
  | _ => (some (false,true,4),some (true,true,16))

def tokens : ℕ → Bits
  | 0 => [true]
  | k+1 => false::false::true::tokens k

def seed (n : ℕ) := R (k:=17) 0 (one n []) []
def initial (j k : ℕ) := R (k:=17) 0 (one j (tokens k)) []

/-- The first sweep creates n+3 ones in front of A and one behind it. -/
theorem launch (n : ℕ) :
    Go program (n+4) (seed n) (R 0 [true] (one (n+3) [])) := by
  have a : Go program 1 (seed n) (L 1 (one n []) [true]) := rfl
  have b := Go.sweepL (show act program 1 true=some (true,false,1) from rfl)
    n [] [true]
  rw [rep_push] at b
  have c : Go program 3 (L 1 [] (one (n+1) [])) (R 0 [true] (one (n+3) [])) := rfl
  exact ((a.plus b).plus c).time (by omega)

theorem triples (k n : ℕ) (r : Bits) :
    Go program (3*k) (R 0 (tokens n) (one (3*k) r))
      (R 0 (tokens (n+k)) r) := by
  induction k generalizing n with
  | zero => rw [Nat.mul_zero,Nat.add_zero];rfl
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega,show n+(k+1)=n+1+k by omega]
    have a : Go program 3 (R 0 (tokens n) (one (3*k+3) r))
        (R 0 (tokens (n+1)) (one (3*k) r)) := rfl
    exact (a.plus (ih (n+1))).time (by omega)

theorem beginBatch (k b : ℕ) :
    Go program (3*k+b+4+3*(k+1))
      (seed (3*k+b)) (R 0 (tokens (k+1)) (one b [])) := by
  have a := triples (k+1) 0 (one b [])
  unfold one at a
  rw [rep_add,Nat.zero_add,show 3*(k+1)+b=3*k+b+3 by omega] at a
  exact (launch _).plus a

/-- A converts one more sparse triple to five consecutive ones. -/
theorem fuse (j k : ℕ) :
    Go program (2*j+8) (initial j (k+1)) (initial (j+5) k) := by
  have a : Go program 1 (initial j (k+1)) (L 1 (one j (tokens (k+1))) [true]) := rfl
  have b := Go.sweepL (show act program 1 true=some (true,false,1) from rfl)
    j (tokens (k+1)) [true]
  rw [rep_push] at b
  have c : Go program 2 (L 1 (tokens (k+1)) (one (j+1) []))
      (R 3 (tokens k) (one (j+4) [])) := rfl
  have d := Go.sweepR (show act program 3 true=some (true,true,3) from rfl)
    (j+4) (tokens k) []
  have e : Go program 1 (R 3 (one (j+4) (tokens k)) []) (initial (j+5) k) := rfl
  exact ((((a.plus b).plus c).plus d).plus e).time (by omega)

theorem collect (j k : ℕ) :
    Go program (k*(2*j+3+5*k)) (initial j k) (seed (j+5*k+1)) := by
  induction k generalizing j with
  | zero =>
    rw [Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
    unfold initial seed one
    simp only [tokens,rep_push]
    rfl
  | succ k ih =>
    rw [show j+5*(k+1)+1=j+5+5*k+1 by omega]
    apply ((fuse j k).plus (ih (j+5))).time
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem batch0 (k : ℕ) :
    Go program (5*k*k+19*k+15) (seed (3*k)) (seed (5*k+6)) := by
  have a := (beginBatch k 0).plus (collect 0 (k+1))
  rw [show 0+5*(k+1)+1=5*k+6 by omega] at a
  apply a.time
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_zero,Nat.mul_assoc]
  rw [show k*(5*k)=5*(k*k) by rw [Nat.mul_left_comm]]
  omega

theorem batch1 (k : ℕ) :
    Go program (5*k*k+25*k+27) (seed (3*k+1)) (seed (5*k+9)) := by
  have a : Go program 5 (R 0 (tokens (k+1)) [true]) (initial 3 (k+1)) := rfl
  have b := ((beginBatch k 1).plus a).plus (collect 3 (k+1))
  rw [show 3+5*(k+1)+1=5*k+9 by omega] at b
  apply b.time
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc]
  rw [show k*(5*k)=5*(k*k) by rw [Nat.mul_left_comm]]
  omega

def gateway (k : ℕ) := R (k:=17) 4 (false::true::tokens (k+1)) []

theorem batch2 (k : ℕ) :
    Go program (6*k+11) (seed (3*k+2)) (gateway k) := by
  have a : Go program 2 (R 0 (tokens (k+1)) [true,true]) (gateway k) := rfl
  exact ((beginBatch k 2).plus a).time (by omega)

private theorem appendBatch {a b x y u v : ℕ}
    (g : Go program u (seed a) (seed b)) (h : Go program v (seed x) (seed y))
    (e : b=x) : Go program (u+v) (seed a) (seed y) := by
  subst x
  exact g.plus h

/-- Sparse output after fourteen completed rows of the five-state prefix.
E0 is now defined. The first step of the second phase starts here. -/
theorem boot : Go program 47176869 (vacant 0) (gateway 4094) := by
  have p0 := batch0 0
  have p1 := appendBatch p0 (batch0 2) rfl
  have p2 := appendBatch p1 (batch1 5) rfl
  have p3 := appendBatch p2 (batch1 11) rfl
  have p4 := appendBatch p3 (batch1 21) rfl
  have p5 := appendBatch p4 (batch0 38) rfl
  have p6 := appendBatch p5 (batch1 65) rfl
  have p7 := appendBatch p6 (batch1 111) rfl
  have p8 := appendBatch p7 (batch0 188) rfl
  have p9 := appendBatch p8 (batch1 315) rfl
  have p10 := appendBatch p9 (batch0 528) rfl
  have p11 := appendBatch p10 (batch0 882) rfl
  have p12 := appendBatch p11 (batch0 1472) rfl
  have p13 := appendBatch p12 (batch1 2455) rfl
  have last : Go program 47152294 (vacant 0) (seed 12284) := p13
  have end' : Go program 24575 (seed 12284) (gateway 4094) := batch2 4094
  exact Go.plus (M:=program) (n:=47152294) (m:=24575) (a:=vacant 0) (b:=seed 12284) (d:=gateway 4094) last end'

end TM17.Tower
#print axioms TM17.Tower.batch0
#print axioms TM17.Tower.batch1
#print axioms TM17.Tower.batch2
#print axioms TM17.Tower.boot
