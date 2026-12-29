import QueueColor
/-! R92. A width-one controller with separate O0 and Q0 instructions.
Adapted from R90 RelayCore; upstream attribution is in NOTICE. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Weave
open Split (mark Marker testTime)

structure Wiring where
  edge : Option (Move 17)
  last : Option (Move 17)

def launchWord : Wiring := ⟨some (true,true,9),some (true,true,15)⟩
def stopWord : Wiring := ⟨some (true,true,9),none⟩

def table (w : Wiring) : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (false,true,4),some (true,true,2))
  | 3 => (some (false,true,14),some (true,true,2))
  | 4 => (some (false,false,4),some (true,false,15))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,16),some (false,false,15))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (w.edge,some (true,true,11))
  | 15 => (some (true,false,9),some (true,false,15))
  | _ => (w.last,some (false,true,8))
def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
variable (w : Wiring)
theorem rules : QueueColor.Rules code labels (table w) := by constructor <;> rfl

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
    Marker n (mark n) ∧ Go (table w) (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test (rules w) hn l r


theorem positive (hn : 2≤n) (bad : ¬n.Prime) : 0<mark n ∧ mark n≤n := by
  have e := (test launchWord hn [] []).1
  have nz : mark n≠0 := fun h => bad (e.zero.mp h)
  have := e.proper
  omega

def startCost (p : ℕ) := 2*p+7
def leftCost (p : ℕ) := startCost p+testTime p
def bothCost (p q : ℕ) := leftCost p+(5+(q-1))+testTime q

theorem launch (hp : 2≤p) (l r : Bits) :
    Go (table w) (startCost p) (march p l r) (trial p (false::l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := false::false::l
  let y := false::r
  have rev := Go.sweepL (show act (table w) 15 true=some (true,false,15) from rfl)
    (k+3) x y
  have post : Go (table w) 7 (L 15 x (one (k+3) y))
      (R 1 (true::true::x) (one (k+1) y)) := rfl
  have clear := Go.sweepR (show act (table w) 1 true=some (false,true,1) from rfl)
    (k+1) (true::true::x) y
  exact ((rev.plus post).plus clear).time (by unfold startCost;omega)


theorem left (hp : 2≤p) (l r : Bits) :
    Go (table w) (leftCost p) (march p l r) (gate p (mark p) (false::l) r) :=
  (launch w hp l r).plus (test w hp (false::l) r).2

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go (table w) (bothCost p q) (march p l (field q r)) (gate q (mark q) (back p l) r) := by
  have t := left w hp.two_le l (field q r)
  rw [(test w hp.two_le l r).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go (table w) 5 (gate p 0 (false::l) (field (e+2) r))
      (R 1 x (one (e+1) (false::r))) := rfl
  have scan := Go.sweepR (show act (table w) 1 true=some (false,true,1) from rfl)
    (e+1) x (false::r)
  exact (t.plus (st.plus scan)).plus (test w hq (back p l) r).2
theorem toEnd (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go (table w) a (gate n a l r)
      (R 2 (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a=b+1 := ⟨a-1,by omega⟩
  let x := one (n-(b+1)+2) (false::l)
  let y := false::r
  have pre : Go (table w) 1 (gate n (b+1) l r) (R 2 x (one b y)) := rfl
  have scan := Go.sweepR (show act (table w) 2 true=some (true,true,2) from rfl)
    b x y
  change Go (table w) b (R 2 x (one b y))
    (R 2 (one b (one (n-(b+1)+2) (false::l))) y) at scan
  unfold one at scan
  rw [rep_add, show b+(n-(b+1)+2)=n+1 by omega] at scan
  exact (pre.plus scan).time (by omega)

theorem shift (l r : Bits) :
    Go (table w) 2 (L 15 (false::true::l) r) (L 15 l (false::true::r)) := rfl

theorem cross (hp : 1≤p) (l r : Bits) :
    Go (table w) 2 (L 15 (false::back p l) r) (march (p-1) l (true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+1 := ⟨p-1,by omega⟩
  rfl

theorem inside (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go (table w) (a+2) (gate n a l (true::r))
      (L 15 (false::one (n+1) (false::l)) (true::r)) :=
  (toEnd w ha le l (true::r)).plus (show Go (table w) 2
      (R 2 (one (n+1) (false::l)) (false::true::r))
      (L 15 (false::one (n+1) (false::l)) (true::r)) from rfl)

theorem outside (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go (table w) (a+4+n) (gate n a l (false::r))
      (L 15 (false::l) (field n (false::r))) := by
  let y := true::false::false::r
  have post : Go (table w) 4 (R 2 (one (n+1) (false::l)) (false::false::r))
      (L 15 (one n (false::l)) y) := rfl
  have scan := Go.sweepL (show act (table w) 15 true=some (true,false,15) from rfl)
    n (false::l) y
  unfold y at scan
  rw [rep_push] at scan
  exact ((toEnd w ha le l (false::r)).plus post).plus scan

theorem fuse (q : ℕ) (l r : Bits) :
    Go (table w) 16 (march 1 l (field q r)) (gate (q+3) (q+1) (false::l) r) := by
  unfold gate
  rw [show q+3-(q+1)+1=3 by omega]
  rfl

end TM17.Weave
#print axioms TM17.Weave.launch
#print axioms TM17.Weave.right
#print axioms TM17.Weave.inside
#print axioms TM17.Weave.outside
#print axioms TM17.Weave.fuse
