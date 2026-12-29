import QueueColor
/-! A two-symbol 16-state machine processing a queue of framed numbers.
1RA1RK_0LE0RB_1LB0RC_0RI1LP_1LG---_0RF1LM_0LG1LH_0LH0LI_0RA1RL_0RJ1RO_1RN1RD_0RL1RF_1LG1RB_0RN0RB_0LP1RC_0LJ1LP
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Queue
open Split (testTime mark Marker)
def table : Machine 16
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (true,false,1),some (false,true,2))
  | 3 => (some (false,true,8),some (true,false,15))
  | 4 => (some (true,false,6),none)
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,9),some (true,true,14))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (false,false,15),some (true,true,2))
  | _ => (some (false,false,9),some (true,false,15))
def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def labels : QueueColor.Labels 16 := ⟨0,1,3,5,6,7,8,10,11,12,4,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

variable {p q n : ℕ}
def gate (n a : ℕ) (l r : Bits) :=
  R (k:=16) 3 (one (n-a+1) (false::l)) (one a (false::r))

def trial (n : ℕ) (l r : Bits) := R (k:=16) 1 (zero (n-1) (true::true::false::l)) (false::r)

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go table (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test rules hn l r

def point (p q : ℕ) (l r : Bits) := trial p (false::l) (one (q+1) (false::r))
def back (p : ℕ) (l : Bits) := one (p+1) (false::false::l)

def probe (p q : ℕ) := testTime p + 5 + (q-1)
def restore (p : ℕ) := testTime p + 1 + (p - mark p + 1) + 1
def shift (p : ℕ) := 2 + (p-2+1) + 1
def leftCost (p : ℕ) := restore p + 2 + shift p
def rightCost (p q : ℕ) := probe p q + restore q + (2+(p+1)+3) + shift p

theorem leftPrime (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go table (probe p q) (point p q l r) (trial q (back p l) r) := by
  have t := (test hp.two_le (false::l) (one (q+1) (false::r))).2
  rw [(test hp.two_le l r).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go table 5 (gate p 0 (false::l) (one (e+2+1) (false::r)))
      (R 1 x (one (e+1) (false::r))) := rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) x (false::r)
  exact (t.plus st).plus scan

theorem rewind (hp : 2≤p) (bad : ¬p.Prime) (l r : Bits) :
    Go table (restore p) (trial p l r) (L 9 l (false::one (p+1) (false::r))) := by
  obtain ⟨m,h⟩ := test hp l r
  have nz : mark p≠0 := fun e => bad (m.zero.mp e)
  have le := m.proper
  obtain ⟨i,eq⟩ : ∃ i,mark p=i+1 := ⟨mark p-1,by omega⟩
  rw [eq] at h
  let z := p-(i+1)+1
  let y := one (i+1) (false::r)
  have st : Go table 1 (gate p (i+1) l r)
      (L 15 (one z (false::l)) y) := rfl
  have scan := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    z (false::l) y
  unfold y one at scan
  rw [rep_add,show z+(i+1)=p+1 by unfold z; omega] at scan
  have last : Go table 1 (L 15 (false::l) (one (p+1) (false::r)))
      (L 9 l (false::one (p+1) (false::r))) := by cases l <;> rfl
  exact (((h.plus st).plus scan).plus last).time (by unfold restore z; omega)

def atLeft (p q : ℕ) (l r : Bits) :=
  R (k:=16) 9 (false::false::l) (one (p+1) (false::one (q+1) (false::r)))

theorem advance (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go table (shift p) (atLeft p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := true::true::false::false::l
  let y := false::one (q+1) (false::r)
  have st : Go table 2 (atLeft (k+2) q l r) (R 2 x (one (k+1) y)) := rfl
  have scan := Go.sweepR (show act table 2 true=some (false,true,2) from rfl)
    (k+1) x y
  have last : Go table 1 (R 2 (zero (k+1) x) y) (point (k+2-1) (q+1) l r) := rfl
  exact ((st.plus scan).plus last).time (by unfold shift; omega)

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (leftCost p) (point p q l r) (point (p-1) (q+1) l r) := by
  have turn : Go table 2
      (L 9 (false::l) (false::one (p+1) (false::one (q+1) (false::r)))) (atLeft p q l r) := rfl
  exact ((rewind hp bad _ _).plus turn).plus (advance hp q l r)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go table (rightCost p q) (point p q l r) (point (p-1) (q+1) l r) := by
  have start := (leftPrime hp hq l r).plus (rewind hq bad _ _)
  let y := false::one (q+1) (false::r)
  have crossing : Go table 2 (L 9 (back p l) y) (L 15 (back p l) y) := rfl
  have scan := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    (p+1) (false::false::l) y
  have turn : Go table 3
      (L 15 (false::false::l) (one (p+1) y)) (atLeft p q l r) := rfl
  exact (start.plus ((crossing.plus scan).plus turn)).plus (advance hp.two_le q l r)

end TM17.Queue
#print axioms TM17.Queue.leftComposite
#print axioms TM17.Queue.rightComposite
