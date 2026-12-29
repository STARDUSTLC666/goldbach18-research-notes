import QueueColor
/-! Direct restart variant of PhaseCore (R87), using M to enter a trial.
The former halting state E now initializes a blank tape and moves the
separator in a composite return. All 34 transitions are defined.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace TM17.Turn
open Split (mark Marker testTime)

def table : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,false,4),some (true,true,2))
  | 3 => (some (false,true,14),some (true,true,2))
  | 4 => (some (true,false,0),some (false,false,15))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,8),some (false,false,16))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,14),some (true,false,9))
  | 15 => (some (false,true,8),some (true,false,15))
  | _ => (some (true,false,0),some (true,false,16))

def code : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def labels : QueueColor.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,12,13⟩
theorem rules : QueueColor.Rules code labels table := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (one (n-a+1) (false::l)) (one a (false::r))
def trial (n : ℕ) (l r : Bits) :=
  R (k:=17) 1 (zero (n-1) (true::true::false::l)) (false::r)
def point (p q : ℕ) (l r : Bits) := trial p (false::l) (one (q+1) (false::r))
def back (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def accepted (p q : ℕ) (l r : Bits) := gate q 0 (back p l) (false::false::r)
def probe (p q : ℕ) := testTime p + 7 + (q-1)
def both (p q : ℕ) := probe p q + testTime q

variable {p q n : ℕ}

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go table (testTime n) (trial n l r) (gate n (mark n) l r) := by
  unfold trial
  rw [show n-1=n-2+1 by omega]
  exact QueueColor.test rules hn l r

theorem leftPrime (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go table (probe p q) (point p q l r) (trial q (back p l) r) := by
  have t := (test hp.two_le (false::l) (one (q+1) (false::r))).2
  rw [(test hp.two_le l r).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::back p l
  have st : Go table 7 (gate p 0 (false::l) (one (e+2+1) (false::r)))
      (R 1 x (one (e+1) (false::r))) := rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) x (false::r)
  exact (t.plus st).plus scan

theorem twoPrimes (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (both p q) (point p q l (false::false::r)) (accepted p q l r) := by
  have t := (test hq.two_le (back p l) (false::false::r)).2
  rw [(test hq.two_le l r).1.zero.mpr hq] at t
  exact (leftPrime hp hq.two_le l _).plus t

def turnCost (n a : ℕ) := 2*n+a+5

/-- Run to the final marker, regardless of its distance from the head. -/
theorem toEnd (n a : ℕ) (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go table (a+2) (gate n a l r)
      (L 15 (one n (false::l)) (false::true::r)) := by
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
  have post : Go table 2 (R 2 (one (n+1) (false::l)) y)
    (L 15 (one n (false::l)) (false::true::r)) := rfl
  exact ((pre.plus scan).plus post).time (by omega)

/-- Shift the split left by one, and rebuild a complete descending trial. -/
theorem turn (n a : ℕ) (hn : 3≤n) (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go table (turnCost n a) (gate n a l r) (trial (n-1) l (true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  let x := false::l
  let y := false::true::r
  have pre := toEnd (k+2) a ha le l r
  have rev := Go.sweepL (show act table 15 true=some (true,false,15) from rfl) (k+2) x y
  have post : Go table 5 (L 15 x (one (k+2) y))
      (R 1 (true::true::x) (one k y)) := by cases k <;> first | rfl | omega
  have clear := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    k (true::true::x) y
  exact (((pre.plus rev).plus post).plus clear).time (by unfold turnCost;omega)

theorem skip (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (testTime p+turnCost p (mark p)) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨m,g⟩ := test (show 2≤p by omega) (false::l) (one (q+1) (false::r))
  have nz : mark p≠0 := fun e => bad (m.zero.mp e)
  exact g.plus (turn p (mark p) hp (by omega) (by have := m.proper; omega) _ _)

/-- Q0 writes the former delimiter. A1 K1 put D at the first marker. -/
theorem join (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go table (q+7) (accepted p q l r)
      (gate (p+q) (q-1) (false::l) (one 3 (false::r))) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::back p l
  let y := false::one 3 (false::r)
  have g : Go table 5 (accepted p (e+2) l r) (L 16 (one (e+1) x) y) := rfl
  have scan := Go.sweepL (show act table 16 true=some (true,false,16) from rfl)
    (e+1) x y
  have post : Go table 3 (L 16 x (one (e+1) y))
      (gate (p+(e+2)) (e+1) (false::l) (one 3 (false::r))) := by
    unfold gate
    rw [show p+(e+2)-(e+1)=p+1 by omega]
    rfl
  exact ((g.plus scan).plus post).time (by omega)

def liftCost (p q : ℕ) := both p q + (q+7) + turnCost (p+q) (q-1)

theorem lift (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (liftCost p q) (point p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  exact ((twoPrimes hp hq l r).plus (join p hq2 l r)).plus
    (turn _ _ (by omega) (by omega) (by omega) _ _)

def pad (l r : Bits) : Tape 17 := ⟨2,zero 6 l,false,zero 5 r⟩

theorem load (l r : Bits) : Go table 54 (pad l r) (point 3 3 l r) := by
  have u : Go table 40 (pad l r) (gate 4 1 (false::l) (one 3 (false::r))) := rfl
  exact u.plus (turn 4 1 (by decide) (by decide) (by decide) _ _)

theorem initial : view (pad [] []) = blank 2 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => exact allZero_zero 6 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 5 allZero_nil j

theorem boot : run table (blank 2) 54=some (view (point 3 3 [] [])) := by
  rw [←initial]
  exact iterate_sound (load [] [])

end TM17.Turn
#print axioms TM17.Turn.turn
#print axioms TM17.Turn.skip
#print axioms TM17.Turn.join
#print axioms TM17.Turn.lift
#print axioms TM17.Turn.boot
