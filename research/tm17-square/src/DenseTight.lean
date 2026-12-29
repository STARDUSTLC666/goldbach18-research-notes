import DenseRow

/-! Adapted from SplitView, SplitJoin and SplitTape.  The first two
zeros on the left suffice for both kinds of rejection.  The third zero
from the older proof can be an arbitrary bit, so a successful row can
load the next record without first scanning an extra zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Dense.Queue
open Split ( testTime rejectTime trial primeTest compositeTest
  accepted rejected leftTime rightTime successTime)

variable (o : Split.Hole) {p q : ℕ}

def pairZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::true::false::false::l))
    (false::one (q+1) (false::false::r))

def firstWord (p : ℕ) (l : Bits) := one (p+1) (false::false::l)

def signalZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 14 (false::one (q+1) (false::firstWord p l)) (false::r)

/-- The state D reads 0 after the left trial is successful. -/
def midZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (firstWord p l) (false::one (q+1) (false::false::r))

def homeZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  L 15 (false::false::l) (one (p+1) (false::one (q+1) (false::false::r)))

theorem leftTest (hp : p.Prime) (q : ℕ) (l r : Bits) :
    Go (Split.table o) (testTime p) (pairZ p q l r) (midZ p q l r) := by
  have h := primeTest o hp (false::l) (one (q+1) (false::false::r))
  have := hp.two_le
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

theorem leftFail (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (Split.table o) (rejectTime p) (pairZ p q l r) (homeZ p q l r) := by
  have h := compositeTest o hp bad (false::l) (one (q+1) (false::false::r))
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

/-- D0 O1 M1 B1^(q−1) enters at divisor q−1, including q=2. -/
theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (Split.table o) (q+2) (midZ p q l r) (trial (q-2) 0 (firstWord p l) (false::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::firstWord p l
  have start : Go (Split.table o) 3 (midZ p (e+2) l r)
      (R 1 x (one (e+1) (false::false::r))) := rfl
  have scan := Go.sweepR (show act (Split.table o) 1 true=some (false,true,1) from rfl)
    (e+1) x (false::false::r)
  exact (start.plus scan).time (by omega)

/-- D0 after a successful right trial reaches the free slot O0. -/
theorem rightTest (p : ℕ) (hq : q.Prime) (l r : Bits) :
    Go (Split.table o) (q+2+testTime q+1) (midZ p q l r) (signalZ p q l r) := by
  have finish : Go (Split.table o) 1 (accepted q (firstWord p l) (false::r))
      (signalZ p q l r) := rfl
  exact ((rightEntry o p hq.two_le l r).plus
    (primeTest o hq (firstWord p l) (false::r))).plus finish

/-- P0 J1 Q0 followed by P1^(p+1) returns to the left failure path.
Here Q is the old R. The separator must stay blank. -/
theorem rightFail (p : ℕ) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (Split.table o) (q+2+rejectTime q+(p+4)) (midZ p q l r) (homeZ p q l r) := by
  let y := false::one (q+1) (false::false::r)
  have bridge : Go (Split.table o) 3 (rejected q (firstWord p l) (false::r))
      (L 15 (firstWord p l) y) := rfl
  have sweep := Go.sweepL (show act (Split.table o) 15 true=some (true,false,15) from rfl)
    (p+1) (false::false::l) y
  have path := (rightEntry o p hq l r).plus
    (compositeTest o hq bad (firstWord p l) (false::r))
  exact (path.plus (bridge.plus sweep)).time (by omega)

/-- Common P0 J0 J0 J1 Q1 C1^(p−1) C0 suffix. -/
theorem restore (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (Split.table o) (p+5) (homeZ p q l r) (pairZ (p-1) (q+1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := true::true::false::false::l
  let y := false::one (q+1) (false::false::r)
  have start : Go (Split.table o) 5 (homeZ (k+2) q l r) (R 2 x (one (k+1) y)) := rfl
  have scan := Go.sweepR (show act (Split.table o) 2 true=some (false,true,2) from rfl)
    (k+1) x y
  have last : Go (Split.table o) 1 (R 2 (zero (k+1) x) y)
      (pairZ (k+2-1) (q+1) l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

theorem doubleZ (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (Split.table o) (successTime p q) (pairZ p q l r) (signalZ p q l r) :=
  (leftTest o hp q l r).plus (rightTest o p hq l r)

theorem leftZ (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (Split.table o) (leftTime p) (pairZ p q l r) (pairZ (p-1) (q+1) l r) :=
  (leftFail o hp bad q l r).plus (restore o hp q l r)

theorem rightZ (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (Split.table o) (rightTime p q) (pairZ p q l r) (pairZ (p-1) (q+1) l r) :=
  ((leftTest o hp q l r).plus (rightFail o p hq bad l r)).plus (restore o hp.two_le q l r)


end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.doubleZ
#print axioms TM17.Dense.Queue.leftZ
#print axioms TM17.Dense.Queue.rightZ
