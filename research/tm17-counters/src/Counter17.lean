import OddClock
/-! R91. Two changes H0 and N0 in the g=1 Relay controller.
This machine enumerates pairs and does not perform a primality test. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
namespace TM17.Counter17
open OddClock

def table : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (true,true,1))
  | 2 => (some (false,true,4),some (true,true,2))
  | 3 => (some (false,true,16),some (true,true,2))
  | 4 => (some (false,false,4),some (true,false,15))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (true,false,7),some (false,false,6))
  | 7 => (some (true,false,0),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,3),some (false,true,14))
  | 10 => (some (false,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (false,true,5))
  | 12 => (some (false,true,1),some (true,false,6))
  | 13 => (some (true,false,0),some (true,true,1))
  | 14 => (some (true,false,14),some (false,false,15))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (true,false,14),some (true,true,11))

def frame (p : ℕ) (r : Bits) := L (k:=17) 15 (one (p+1) [false,false]) (false::r)
def pair (p q : ℕ) := frame p (one (q+1) [])
def root (p : ℕ) (r : Bits) := L (k:=17) 15 [false,false] (one (p+1) (false::r))
def trial (p : ℕ) (r : Bits) :=
  R (k:=17) 1 (one (p-1) [false,true,false,false]) (false::r)
def stage (a b : ℕ) (r : Bits) :=
  R (k:=17) 10 (one (a+2) [false,false]) (zero b (true::false::r))

theorem rewind (p : ℕ) (r : Bits) : Go table (p+1) (frame p r) (root p r) :=
  Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    (p+1) [false,false] (false::r)

theorem launch (p : ℕ) (h : 2≤p) (r : Bits) :
    Go table (p+6) (root p r) (trial p r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  have pre : Go table 7 (root (k+2) r)
      (R 1 [false,true,false,false] (one (k+1) (false::r))) := rfl
  have scan := Go.sweepR (show act table 1 true=some (true,true,1) from rfl)
    (k+1) [false,true,false,false] (false::r)
  exact (pre.plus scan).time (by omega)

theorem pass (p : ℕ) (h : 2≤p) (r : Bits) :
    Go table (p+5) (trial p r) (stage 0 (p-2) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  have pre : Go table 2 (trial (k+2) r)
      (L 6 (one k [false,true,false,false]) (true::false::r)) := rfl
  have scan := Go.sweepL (show act table 6 true=some (false,false,6) from rfl)
    k [false,true,false,false] (true::false::r)
  have post : Go table 5 (L 6 [false,true,false,false] (zero k (true::false::r)))
      (stage 0 k r) := rfl
  exact ((pre.plus scan).plus post).time (by omega)

theorem pairs (m a b : ℕ) (r : Bits) :
    Go table (4*m) (stage a (2*m+b) r) (stage (2*m+a) b r) := by
  induction m generalizing a with
  | zero => simp only [Nat.mul_zero,Nat.zero_add];rfl
  | succ m ih =>
    rw [show 2*(m+1)+b=2*m+b+2 by omega,show 2*(m+1)+a=2*m+(a+2) by omega]
    have pre : Go table 4 (stage a (2*m+b+2) r) (stage (a+2) (2*m+b) r) := rfl
    exact (pre.plus (ih (a+2))).time (by omega)

theorem shift (a : ℕ) (r : Bits) :
    Go table (5*(2*a+3)+33) (frame (2*a+3) (true::r)) (frame (2*a+1) (true::true::true::r)) := by
  let p := 2*a+3
  have big : 2≤p := by unfold p;omega
  have work := ((rewind p (true::r)).plus (launch p big _)).plus (pass p big _)
  rw [show p-2=2*a+1 by unfold p;omega] at work
  have post : Go table 27 (stage (2*a) 1 (true::r)) (frame (2*a+1) (true::true::true::r)) := rfl
  exact ((work.plus (pairs a 0 1 _)).plus post).time (by unfold p;omega)

theorem merge (q : ℕ) :
    Go table (2*q+24) (frame 1 (one (q+1) [false,false])) (root (q+3) [false]) := by
  have pre : Go table 17 (frame 1 (one (q+1) [false,false]))
      (R 2 (one 4 [false,false]) (one q [false,false])) := rfl
  have scan := Go.sweepR (show act table 2 true=some (true,true,2) from rfl)
    q (one 4 [false,false]) [false,false]
  unfold one at scan
  rw [rep_add] at scan
  have post : Go table 4 (R 2 (one (q+4) [false,false]) [false,false])
      (L 15 (one (q+3) [false,false]) [true,false,false]) := rfl
  have rev := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    (q+3) [false,false] [true,false,false]
  rw [rep_push] at rev
  exact (((pre.plus scan).plus post).plus rev).time (by omega)

theorem restart (b : ℕ) :
    Go table (6*(2*b+1)+48) (frame 1 (one (2*b+2) [false,false])) (pair (2*b+3) 1) := by
  let n := 2*b+1+3
  have big : 2≤n := by unfold n;omega
  have work := ((merge (2*b+1)).plus (launch n big _)).plus (pass n big _)
  rw [show n-2=2*(b+1)+0 by unfold n;omega] at work
  have post : Go table 5 (stage (2*(b+1)) 0 [false]) (pair (2*b+3) 1) := by
    rw [show 2*(b+1)=2*b+2 by omega];rfl
  exact ((work.plus (pairs (b+1) 0 0 _)).plus post).time (by unfold n;omega)

def cost : Cost := ⟨9,fun a _ => 5*(2*a+3)+33,fun b => 6*(2*b+1)+48⟩

theorem boot : run table (blank 6) 9=some (view (pair 1 1)) := by
  let init : Tape 17 := ⟨6,[false,false,false,false],false,[false,false]⟩
  have same : view init = blank 6 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        change [false,false][n]?.getD false=false
        cases n with
        | zero => rfl
        | succ n => cases n <;> simp
    | negSucc j =>
      change [false,false,false,false][j]?.getD false=false
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => rfl
          | succ j => cases j <;> simp
  rw [←same]
  exact iterate_sound (show Go table 9 init (pair 1 1) from rfl)

theorem plan : Schedule table 6 cost (fun p q => view (pair p q)) where
  boot := boot
  inner a b := iterate_sound (shift a (one (2*b+1) []))
  next b := by
    have pad : view (frame 1 (one (2*b+2) [false,false])) = view (pair 1 (2*b+1)) :=
      rightPad (2*b+2) 2 [true,false,false] 15 true
    rw [←pad]
    exact iterate_sound (restart b)

theorem visit (a b : ℕ) :
    run table (blank 6) (atPair cost a b) = some (view (pair (2*a+1) (2*b+1))) :=
  OddClock.visit plan _ _

end TM17.Counter17
#print axioms TM17.Counter17.shift
#print axioms TM17.Counter17.restart
#print axioms TM17.Counter17.visit
