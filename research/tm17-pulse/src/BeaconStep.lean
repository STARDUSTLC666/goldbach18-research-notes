import BeaconCore
/-! The cell after the first marker selects the middle or right marker.
P looks for the middle, J looks for the guard. If the middle is missing
P hits the guard and C reads one. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Beacon
open Split (mark testTime trialCost)
variable {a n p q : ℕ}

def probe (n : ℕ) (l r : Bits) :=
  R (k:=17) 4 (zero (n+1) (true::l)) (true::r)

def returnWord (p : ℕ) (l r : Bits) :=
  L (k:=17) 9 (zero p (true::l)) (true::r)

def focus (p : ℕ) (l r : Bits) :=
  R (k:=17) 1 (zero (p-1) (true::false::true::l)) (true::r)

theorem seek (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go machine a (gate n a l r) (probe n l r) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  let k := n-(b+1)+1
  have start : Go machine 1 (gate n (b+1) l r)
      (R 4 (zero (k+1) (true::l)) (zero b (true::r))) := rfl
  have scan := Go.sweepR (show act machine 4 false=some (false,true,4) from rfl)
    b (zero (k+1) (true::l)) (true::r)
  unfold zero at scan
  rw [rep_add,show b+(k+1)=n+1 by unfold k;omega] at scan
  exact (start.plus scan).time (by omega)

theorem oneMark (p : ℕ) (l r : Bits) :
    Go machine 4 (probe p l (false::r)) (returnWord p l (false::false::r)) := rfl

theorem twoMarks (n : ℕ) (l r : Bits) :
    Go machine (4+n) (probe n l (true::r))
      (L 15 (true::l) (zero (n+1) (true::true::r))) := by
  have start : Go machine 4 (probe n l (true::r))
      (L 15 (zero n (true::l)) (false::true::true::r)) := rfl
  have scan := Go.sweepL (show act machine 15 false=some (false,false,15) from rfl)
    n (true::l) (false::true::true::r)
  rw [rep_push] at scan
  exact start.plus scan

theorem twoShift (p q : ℕ) (l r : Bits) :
    Go machine (4+q+2) (probe q (zero (p+1) (true::l)) (true::r))
      (returnWord p l (zero (q+2) (true::true::r))) := by
  have turn : Go machine 2
      (L 15 (true::zero (p+1) (true::l)) (zero (q+1) (true::true::r)))
      (returnWord p l (zero (q+2) (true::true::r))) := rfl
  exact (twoMarks q _ _).plus turn

theorem reset (hp : 3≤p) (l r : Bits) :
    Go machine (2*p+3) (returnWord p l r) (focus (p-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+3 := ⟨p-3,by omega⟩
  have sweep := Go.sweepL (show act machine 9 false=some (false,false,9) from rfl)
    (k+3) (true::l) (true::r)
  have turn : Go machine 6 (L 9 (true::l) (zero (k+3) (true::r)))
      (R 1 (false::true::false::true::l) (zero k (true::r))) := rfl
  have home := Go.sweepR (show act machine 1 false=some (false,true,1) from rfl)
    k (false::true::false::true::l) (true::r)
  rw [rep_push] at home
  exact ((sweep.plus turn).plus home).time (by omega)


def leftTime (p : ℕ) := testTime p + mark p + 4 + (2*p+3)
def bothTime (p q : ℕ) := testTime p + (q+4) + testTime q
def rightTime (p q : ℕ) := bothTime p q + mark q + (4+q+2) + (2*p+3)
def accepted (p q : ℕ) (l r : Bits) := gate q 0 (zero (p+1) (true::true::l)) (true::r)

theorem advance (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go machine (mark n) (gate n (mark n) l r) (probe n l r) := by
  have f := (test hn l r).1
  have z : mark n≠0 := fun e => bad (f.zero.mp e)
  have lt := f.proper
  exact seek (by omega) (by omega) l r

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go machine (leftTime p) (point p q l r) (point (p-1) (q+1) l r) :=
  (((left (by omega : 2≤p) q (true::l) r).plus (advance (by omega : 2≤p) bad _ _)).plus
    (oneMark p (true::l) (zero q (true::true::r)))).plus (reset hp _ _)

theorem rightComposite (large : 3≤p) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (rightTime p q) (point p q l r) (point (p-1) (q+1) l r) :=
  (((right hp hq (true::l) r).plus (advance hq bad _ _)).plus
    (twoShift p q (true::l) r)).plus (reset large _ _)

def stopWord (q : ℕ) (l r : Bits) :=
  R (k:=17) 2 l (true::zero (q+6) (true::true::r))

theorem noMiddle (q : ℕ) (l r : Bits) :
    Go machine (14+(q+2)+(4+(q+4))+1)
      (returnWord 2 (true::l) (zero (q+2) (true::true::r))) (stopWord q l r) := by
  have erase : Go machine 14 (returnWord 2 (true::l) (zero (q+2) (true::true::r)))
      (gate (q+4) (q+2) (true::l) (true::r)) := by
    unfold gate
    rw [show q+4-(q+2)+1=3 by omega]
    rfl
  have across := seek (by omega : 0<q+2) (by omega : q+2≤q+4) (true::l) (true::r)
  have last : Go machine 1 (L 15 (true::true::l) (zero (q+4+1) (true::true::r)))
      (stopWord q l r) := rfl
  exact ((erase.plus across).plus (twoMarks (q+4) _ _)).plus last

def endTime (q : ℕ) := bothTime 2 q + mark q + 3*q + 31

theorem edge (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (endTime q) (point 2 q l r) (stopWord q l r) := by
  have init := (right Nat.prime_two hq (true::l) r).plus (advance hq bad _ _)
  have ret := init.plus (twoShift 2 q (true::l) r)
  exact (ret.plus (noMiddle q l r)).time (by unfold endTime bothTime;omega)

theorem failureHalt (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    HaltAt (view (point 2 q l r)) (endTime q) :=
  ⟨_,iterate_sound (edge hq bad l r),rfl⟩

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r) (accepted p q l r) := by
  have h := right hp hq.two_le (true::l) r
  rw [(test hq.two_le l r).1.zero.mpr hq] at h
  exact h

theorem reload (p q : ℕ) (l r : Bits) :
    Go machine 2 (accepted p q l r)
      (trial q p (true::l) (false::r)) := rfl

def transferTime (p q x : ℕ) :=
  2 + trialCost q p + x + 4 + (2*(p+q+2)+3)

/-- A fixed four-cell suffix recreates a full trial in the same residue class. -/
theorem transfer (hq : 2≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ x, 0<x ∧ x≤q ∧ x+1 ∣ p+q+2 ∧
      (∀ d, x+1<d → d≤q+1 → ¬d ∣ p+q+2) ∧
      ∀ r, Go machine (transferTime p q x) (accepted p q l (more r))
        (point (p+q+1) 3 l r) := by
  have witness (r : Bits) := bounded q p (p+q+2) (by omega) (true::l) (false::more r)
  obtain ⟨x,⟨dv,bd,maximal⟩,_⟩ := witness []
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) (by omega)
  refine ⟨x,pos,bd,dv,maximal,?_⟩
  intro r
  obtain ⟨y,⟨dy,by',my⟩,g⟩ := witness r
  rcases lt_trichotomy y x with lt|rfl|gt
  · exact (my (x+1) (by omega) (by omega) dv).elim
  · have h1 := (reload p q l (more r)).plus g
    have h2 := h1.plus (seek pos (by omega) _ _)
    have h3 := h2.plus (oneMark (p+q+2) (true::l) (more r))
    exact h3.plus (reset (by omega : 3≤p+q+2) _ _)
  exact (maximal (y+1) (by omega) (by omega) dy).elim

theorem success (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (more r)) (point (p+q+1) 3 l r) := by
  obtain ⟨x,_,_,_,_,g⟩ := transfer hq.two_le he l
  exact ⟨_,by unfold bothTime transferTime;omega,fun r => (doublePrime hp hq _ _).plus (g r)⟩

end TM17.Beacon
#print axioms TM17.Beacon.leftComposite
#print axioms TM17.Beacon.rightComposite
#print axioms TM17.Beacon.failureHalt
#print axioms TM17.Beacon.transfer
#print axioms TM17.Beacon.success
