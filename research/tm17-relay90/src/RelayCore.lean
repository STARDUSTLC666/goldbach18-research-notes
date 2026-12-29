import QueueColor
/-! R90. While counting smaller odd primes the same two separators
move along the tape. The final pass joins the first two fields.
Based on TurnCore (R88) and the two-sided return in JumpCore (R89).
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Relay
open Split (mark Marker testTime)
def table : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (false,true,4),some (true,true,2))
  | 3 => (some (false,true,16),some (true,true,2))
  | 4 => (some (false,false,4),some (true,false,15))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,3),some (false,true,14))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,14),some (false,false,15))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (true,false,14),some (true,true,11))
def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (one (n-a+1) (false::l)) (one a (false::r))
def trial (n : ℕ) (l r : Bits) :=
  R (k:=17) 1 (zero (n-1) (true::true::false::l)) (false::r)

def back (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def field (q : ℕ) (r : Bits) := one (q+1) (false::r)
def march (p : ℕ) (l r : Bits) := L (k:=17) 15 (back p l) (false::r)
def pair (p q : ℕ) (l r : Bits) := march p l (field q (false::r))
def triple (p q z : ℕ) (l r : Bits) := march p l (field q (field z (false::r)))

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

def startCost (p : ℕ) := 2*p+7
def leftCost (p : ℕ) := startCost p+testTime p
def bothCost (p q : ℕ) := leftCost p+(5+(q-1))+testTime q

theorem launch (hp : 2≤p) (l r : Bits) :
    Go table (startCost p) (march p l r) (trial p (false::l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := false::false::l
  let y := false::r
  have rev := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    (k+3) x y
  have post : Go table 7 (L 15 x (one (k+3) y))
      (R 1 (true::true::x) (one (k+1) y)) := rfl
  have clear := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (k+1) (true::true::x) y
  exact ((rev.plus post).plus clear).time (by unfold startCost;omega)


theorem left (hp : 2≤p) (l r : Bits) :
    Go table (leftCost p) (march p l r) (gate p (mark p) (false::l) r) :=
  (launch hp l r).plus (test hp (false::l) r).2

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go table (bothCost p q) (march p l (field q r)) (gate q (mark q) (back p l) r) := by
  have t := left hp.two_le l (field q r)
  rw [(test hp.two_le l r).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go table 5 (gate p 0 (false::l) (field (e+2) r))
      (R 1 x (one (e+1) (false::r))) := rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) x (false::r)
  exact (t.plus (st.plus scan)).plus (test hq (back p l) r).2
theorem toEnd (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go table a (gate n a l r)
      (R 2 (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  let x := one (n-(b+1)+2) (false::l)
  let y := false::r
  have pre : Go table 1 (gate n (b+1) l r) (R 2 x (one b y)) := rfl
  have scan := Go.sweepR (show act table 2 true=some (true,true,2) from rfl)
    b x y
  change Go table b (R 2 x (one b y))
    (R 2 (one b (one (n-(b+1)+2) (false::l))) y) at scan
  unfold one at scan
  rw [rep_add, show b+(n-(b+1)+2)=n+1 by omega] at scan
  exact (pre.plus scan).time (by omega)

theorem shift (l r : Bits) :
    Go table 5 (L 15 (false::true::true::l) r) (L 15 l (false::true::true::r)) := rfl

theorem cross (hp : 2≤p) (l r : Bits) :
    Go table 5 (L 15 (false::back p l) r) (march (p-2) l (true::true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  rfl

theorem inside (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go table (a+2) (gate n a l (true::r))
      (L 15 (false::one (n+1) (false::l)) (true::r)) :=
  (toEnd ha le l (true::r)).plus (show Go table 2
      (R 2 (one (n+1) (false::l)) (false::true::r))
      (L 15 (false::one (n+1) (false::l)) (true::r)) from rfl)

theorem outside (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go table (a+4+n) (gate n a l (false::r))
      (L 15 (false::l) (field n (false::r))) := by
  let y := true::false::false::r
  have post : Go table 4 (R 2 (one (n+1) (false::l)) (false::false::r))
      (L 15 (one n (false::l)) y) := rfl
  have scan := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    n (false::l) y
  unfold y at scan
  rw [rep_push] at scan
  exact ((toEnd ha le l (false::r)).plus post).plus scan

theorem fuse (q : ℕ) (l r : Bits) :
    Go table 16 (march 1 l (field q r)) (gate (q+3) (q+1) (false::l) r) := by
  unfold gate
  rw [show q+3-(q+1)+1=3 by omega]
  rfl

end TM17.Relay
#print axioms TM17.Relay.launch
#print axioms TM17.Relay.right
#print axioms TM17.Relay.inside
#print axioms TM17.Relay.outside
#print axioms TM17.Relay.fuse
