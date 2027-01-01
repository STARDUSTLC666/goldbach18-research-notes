import QueueColor
/-! Adapted from Queue16 R86 by interchanging tape symbols.
0RK0RA_1RB1LE_1RC0LB_0LP1RI_---0LG_0LM1RF_0LH1LG_1LI1LH_0RL1RA_0RO1RJ_0RD0RN_0RF1RL_0RB0LG_1RB1RN_0RC1LP_0LP1LJ
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Three
open Split (testTime mark Marker)
def table : Machine 16
  | 0 => (some (false,true,10),some (false,true,0))
  | 1 => (some (true,true,1),some (true,false,4))
  | 2 => (some (true,true,2),some (false,false,1))
  | 3 => (some (false,false,15),some (true,true,8))
  | 4 => (none,some (false,false,6))
  | 5 => (some (false,false,12),some (true,true,5))
  | 6 => (some (false,false,7),some (true,false,6))
  | 7 => (some (true,false,8),some (true,false,7))
  | 8 => (some (false,true,11),some (true,true,0))
  | 9 => (some (false,true,14),some (true,true,9))
  | 10 => (some (false,true,3),some (false,true,13))
  | 11 => (some (false,true,5),some (true,true,11))
  | 12 => (some (false,true,1),some (false,false,6))
  | 13 => (some (true,true,1),some (true,true,13))
  | 14 => (some (false,true,2),some (true,false,15))
  | _ => (some (false,false,15),some (true,false,9))
def code : QueueColor.Code := ⟨false,false,true,true,true,false⟩
def labels : QueueColor.Labels 16 := ⟨0,1,3,5,6,7,8,10,11,12,4,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

variable {p q n : ℕ}
def gate (n a : ℕ) (l r : Bits) :=
  R (k:=16) 3 (zero (n-a+1) (true::l)) (zero a (true::r))

def trial (n : ℕ) (l r : Bits) := R (k:=16) 1 (one (n-1) (false::false::true::l)) (true::r)

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go table (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test rules hn l r

def point (p q : ℕ) (l r : Bits) := trial p (true::l) (zero (q+1) (true::r))
def back (p : ℕ) (l : Bits) := zero (p+1) (true::true::l)

def probe (p q : ℕ) := testTime p + 5 + (q-1)
def restore (p : ℕ) := testTime p + 1 + (p - mark p + 1) + 1
def shift (p : ℕ) := 2 + (p-2+1) + 1
def leftCost (p : ℕ) := restore p + 2 + shift p
def rightCost (p q : ℕ) := probe p q + restore q + (2+(p+1)+3) + shift p

theorem leftPrime (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go table (probe p q) (point p q l r) (trial q (back p l) r) := by
  have t := (test hp.two_le (true::l) (zero (q+1) (true::r))).2
  rw [(test hp.two_le l r).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::false::true::back p l
  have st : Go table 5 (gate p 0 (true::l) (zero (e+2+1) (true::r)))
      (R 1 x (zero (e+1) (true::r))) := rfl
  have scan := Go.sweepR (show act table 1 false=some (true,true,1) from rfl)
    (e+1) x (true::r)
  exact (t.plus st).plus scan

theorem rewind (hp : 2≤p) (bad : ¬p.Prime) (l r : Bits) :
    Go table (restore p) (trial p l r) (L 9 l (true::zero (p+1) (true::r))) := by
  obtain ⟨m,h⟩ := test hp l r
  have nz : mark p≠0 := fun e => bad (m.zero.mp e)
  have le := m.proper
  obtain ⟨i,eq⟩ : ∃ i,mark p=i+1 := ⟨mark p-1,by omega⟩
  rw [eq] at h
  let z := p-(i+1)+1
  let y := zero (i+1) (true::r)
  have st : Go table 1 (gate p (i+1) l r)
      (L 15 (zero z (true::l)) y) := rfl
  have scan := Go.sweepL (show act table 15 false=some (false,false,15) from rfl)
    z (true::l) y
  unfold y zero at scan
  rw [rep_add,show z+(i+1)=p+1 by unfold z; omega] at scan
  have last : Go table 1 (L 15 (true::l) (zero (p+1) (true::r)))
      (L 9 l (true::zero (p+1) (true::r))) := by cases l <;> rfl
  exact (((h.plus st).plus scan).plus last).time (by unfold restore z; omega)

def atLeft (p q : ℕ) (l r : Bits) :=
  R (k:=16) 9 (true::true::l) (zero (p+1) (true::zero (q+1) (true::r)))

theorem advance (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go table (shift p) (atLeft p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := false::false::true::true::l
  let y := true::zero (q+1) (true::r)
  have st : Go table 2 (atLeft (k+2) q l r) (R 2 x (zero (k+1) y)) := rfl
  have scan := Go.sweepR (show act table 2 false=some (true,true,2) from rfl)
    (k+1) x y
  have last : Go table 1 (R 2 (one (k+1) x) y) (point (k+2-1) (q+1) l r) := rfl
  exact ((st.plus scan).plus last).time (by unfold shift; omega)

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (leftCost p) (point p q l r) (point (p-1) (q+1) l r) := by
  have turn : Go table 2
      (L 9 (true::l) (true::zero (p+1) (true::zero (q+1) (true::r)))) (atLeft p q l r) := rfl
  exact ((rewind hp bad _ _).plus turn).plus (advance hp q l r)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go table (rightCost p q) (point p q l r) (point (p-1) (q+1) l r) := by
  have start := (leftPrime hp hq l r).plus (rewind hq bad _ _)
  let y := true::zero (q+1) (true::r)
  have crossing : Go table 2 (L 9 (back p l) y) (L 15 (back p l) y) := rfl
  have scan := Go.sweepL (show act table 15 false=some (false,false,15) from rfl)
    (p+1) (true::true::l) y
  have turn : Go table 3
      (L 15 (true::true::l) (zero (p+1) y)) (atLeft p q l r) := rfl
  exact (start.plus ((crossing.plus scan).plus turn)).plus (advance hp.two_le q l r)

end TM17.Three
#print axioms TM17.Three.leftComposite
#print axioms TM17.Three.rightComposite
