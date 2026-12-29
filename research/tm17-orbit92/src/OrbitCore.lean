import QueueColor
/-! Orbit starts on a blank tape in D. Modified from the Relay17
trial interface, with a moving left boundary after a success. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Orbit
open Split (mark Marker testTime)
def table : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (false,true,15),some (true,false,14))
  | 3 => (some (false,true,16),some (true,true,4))
  | 4 => (some (true,false,14),some (true,true,4))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,3),some (false,true,14))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,2),some (false,false,15))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (true,true,14),some (true,true,11))
def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (one (n-a+1) (false::l)) (one a (false::r))
def trial (n : ℕ) (l r : Bits) :=
  R (k:=17) 1 (zero (n-1) (true::true::false::l)) (false::r)

def back (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def front (p : ℕ) (l r : Bits) :=
  L (k:=17) 15 (false::false::l) (one (p+1) (false::r))
def entry (p q : ℕ) (l : Bits) := front p l (one (q+1) [])
def input (p q : ℕ) := view (entry p q [])

theorem fresh (p q : ℕ) : view (entry p q [false]) = input p q := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | ofNat j => cases j <;> rfl
  | negSucc j => exact (allZero_zero 2 allZero_nil j).trans (allZero_zero 1 allZero_nil j).symm

variable {p q n a : ℕ}

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go table (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test rules hn l r


theorem positive (hn : 2≤n) (bad : ¬n.Prime) : 0<mark n ∧ mark n≤n := by
  have e := (test hn [] []).1
  have nz : mark n≠0 := fun h => bad (e.zero.mp h)
  have := e.proper
  omega

def startCost (p : ℕ) := 7+(p-1)
def leftCost (p : ℕ) := startCost p+testTime p
def bothCost (p q : ℕ) := leftCost p+(5+(q-1))+testTime q

theorem launch (hp : 2≤p) (l r : Bits) :
    Go table (startCost p) (front p l r) (trial p (false::l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := false::false::l
  let y := false::r
  have post : Go table 7 (L 15 x (one (k+3) y))
      (R 1 (true::true::x) (one (k+1) y)) := rfl
  have clear := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (k+1) (true::true::x) y
  exact post.plus clear


theorem left (hp : 2≤p) (l r : Bits) :
    Go table (leftCost p) (front p l r) (gate p (mark p) (false::l) r) :=
  (launch hp l r).plus (test hp (false::l) r).2

theorem right (hp : p.Prime) (hq : 2≤q) (l : Bits) :
    Go table (bothCost p q) (entry p q l) (gate q (mark q) (back p l) []) := by
  have t := left hp.two_le l (one (q+1) [])
  rw [(test hp.two_le l []).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go table 5 (gate p 0 (false::l) (one (e+2+1) []))
      (R 1 x (one (e+1) [])) := rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) x []
  exact (t.plus (st.plus scan)).plus (test hq (back p l) []).2

theorem toEnd (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go table a (gate n a l r)
      (R 4 (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  let x := one (n-(b+1)+2) (false::l)
  let y := false::r
  have pre : Go table 1 (gate n (b+1) l r) (R 4 x (one b y)) := rfl
  have scan := Go.sweepR (show act table 4 true=some (true,true,4) from rfl)
    b x y
  change Go table b (R 4 x (one b y))
    (R 4 (one b (one (n-(b+1)+2) (false::l))) y) at scan
  unfold one at scan
  rw [rep_add, show b+(n-(b+1)+2)=n+1 by omega] at scan
  exact (pre.plus scan).time (by omega)

theorem eraseOne (l r : Bits) :
    Go table 5 (L 15 (false::true::l) r) (L 15 (false::l) (true::r)) := rfl

theorem erase (n : ℕ) (l r : Bits) :
    Go table (5*n) (L 15 (false::one n l) r) (L 15 (false::l) (one n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have seq := (eraseOne (one n l) r).plus (ih (true::r))
    unfold one at seq
    rw [rep_push] at seq
    exact seq.time (by omega)

end TM17.Orbit
#print axioms TM17.Orbit.left
#print axioms TM17.Orbit.right
#print axioms TM17.Orbit.erase
