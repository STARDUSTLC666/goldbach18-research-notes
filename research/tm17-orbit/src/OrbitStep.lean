import OrbitCore
/-! R84. The same rightward composite probe can locate either end.
A successful reset consumes four blank cells and no external marks.
C reading zero participates in both the reset and the exhaustion path.
Adapted from R80 BeaconStep. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Orbit17
open Split (mark testTime trialCost)
variable {a n p q : ℕ}

def probe (n : ℕ) (l r : Bits) :=
  R (k:=17) 4 (one (n+1) (false::l)) (false::r)

def returnWord (p : ℕ) (l r : Bits) :=
  L (k:=17) 9 (one p (false::l)) (false::r)

def focus (p : ℕ) (l r : Bits) :=
  R (k:=17) 1 (one (p-1) (false::true::false::l)) (false::r)

theorem seek (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go machine a (gate n a l r) (probe n l r) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  let k := n-(b+1)+1
  have start : Go machine 1 (gate n (b+1) l r)
      (R 4 (one (k+1) (false::l)) (one b (false::r))) := rfl
  have scan := Go.sweepR (show act machine 4 true=some (true,true,4) from rfl)
    b (one (k+1) (false::l)) (false::r)
  unfold one at scan
  rw [rep_add,show b+(k+1)=n+1 by unfold k;omega] at scan
  exact (start.plus scan).time (by omega)

theorem oneMark (p : ℕ) (l r : Bits) :
    Go machine 4 (probe p l (true::r)) (returnWord p l (true::true::r)) := rfl

theorem twoMarks (n : ℕ) (l r : Bits) :
    Go machine (4+n) (probe n l (false::r))
      (L 15 (false::l) (one (n+1) (false::false::r))) := by
  have start : Go machine 4 (probe n l (false::r))
      (L 15 (one n (false::l)) (true::false::false::r)) := rfl
  have scan := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    n (false::l) (true::false::false::r)
  rw [rep_push] at scan
  exact start.plus scan

theorem twoShift (p q : ℕ) (l r : Bits) :
    Go machine (4+q+2) (probe q (one (p+1) (false::l)) (false::r))
      (returnWord p l (one (q+2) (false::false::r))) := by
  have turn : Go machine 2
      (L 15 (false::one (p+1) (false::l)) (one (q+1) (false::false::r)))
      (returnWord p l (one (q+2) (false::false::r))) := rfl
  exact (twoMarks q _ _).plus turn

theorem reset (hp : 3≤p) (l r : Bits) :
    Go machine (2*p+3) (returnWord p l r) (focus (p-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+3 := ⟨p-3,by omega⟩
  have sweep := Go.sweepL (show act machine 9 true=some (true,false,9) from rfl)
    (k+3) (false::l) (false::r)
  have turn : Go machine 6 (L 9 (false::l) (one (k+3) (false::r)))
      (R 1 (true::false::true::false::l) (one k (false::r))) := rfl
  have home := Go.sweepR (show act machine 1 true=some (true,true,1) from rfl)
    k (true::false::true::false::l) (false::r)
  rw [rep_push] at home
  exact ((sweep.plus turn).plus home).time (by omega)


def leftTime (p : ℕ) := testTime p + mark p + 4 + (2*p+3)
def bothTime (p q : ℕ) := testTime p + (q+6) + testTime q
def rightTime (p q : ℕ) := bothTime p q + mark q + (4+q+2) + (2*p+3)
def accepted (p q : ℕ) (l r : Bits) := gate q 0 (one (p+1) (false::false::l)) (false::r)

theorem advance (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go machine (mark n) (gate n (mark n) l r) (probe n l r) := by
  have f := (test hn l r).1
  have z : mark n≠0 := fun e => bad (f.zero.mp e)
  have lt := f.proper
  exact seek (by omega) (by omega) l r

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go machine (leftTime p) (point p q l r) (point (p-1) (q+1) l r) :=
  (((left (by omega : 2≤p) q (false::l) r).plus (advance (by omega : 2≤p) bad _ _)).plus
    (oneMark p (false::l) (one q (false::false::r)))).plus (reset hp _ _)

theorem rightComposite (large : 3≤p) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (rightTime p q) (point p q l r) (point (p-1) (q+1) l r) :=
  (((right hp hq (false::l) r).plus (advance hq bad _ _)).plus
    (twoShift p q (false::l) r)).plus (reset large _ _)

def stopWord (q : ℕ) (l r : Bits) :=
  R (k:=17) 2 l (false::one (q+6) (false::false::r))

theorem noMiddle (q : ℕ) (l r : Bits) :
    Go machine (14+(q+2)+(4+(q+4))+1)
      (returnWord 2 (false::l) (one (q+2) (false::false::r))) (stopWord q l r) := by
  have erase : Go machine 14 (returnWord 2 (false::l) (one (q+2) (false::false::r)))
      (gate (q+4) (q+2) (false::l) (false::r)) := by
    unfold gate
    rw [show q+4-(q+2)+1=3 by omega]
    rfl
  have across := seek (by omega : 0<q+2) (by omega : q+2≤q+4) (false::l) (false::r)
  have last : Go machine 1 (L 15 (false::false::l) (one (q+4+1) (false::false::r)))
      (stopWord q l r) := rfl
  exact ((erase.plus across).plus (twoMarks (q+4) _ _)).plus last

def endTime (q : ℕ) := bothTime 2 q + mark q + 3*q + 31

theorem edge (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (endTime q) (point 2 q l r) (stopWord q l r) := by
  have init := (right Nat.prime_two hq (false::l) r).plus (advance hq bad _ _)
  have ret := init.plus (twoShift 2 q (false::l) r)
  exact (ret.plus (noMiddle q l r)).time (by unfold endTime bothTime;omega)

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r) (accepted p q l r) := by
  have h := right hp hq.two_le (false::l) r
  rw [(test hq.two_le l r).1.zero.mpr hq] at h
  exact h

theorem reload (p q : ℕ) (l r : Bits) :
    Go machine 12 (accepted p q l (more r))
      (trial q p (false::l) (true::true::true::false::false::r)) := rfl

def transferTime (p q x : ℕ) :=
  12 + trialCost q p + x + 4 + (2*(p+q+2)+3)

/-- A fixed four-cell suffix recreates a full trial in the same residue class. -/
theorem transfer (hq : 2≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ x, 0<x ∧ x≤q ∧ x+1 ∣ p+q+2 ∧
      (∀ d, x+1<d → d≤q+1 → ¬d ∣ p+q+2) ∧
      ∀ r, Go machine (transferTime p q x) (accepted p q l (more r))
        (point (p+q+1) 3 l r) := by
  have witness (r : Bits) := bounded q p (p+q+2) (by omega) (false::l) (true::true::true::false::false::r)
  obtain ⟨x,⟨dv,bd,maximal⟩,_⟩ := witness []
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) (by omega)
  refine ⟨x,pos,bd,dv,maximal,?_⟩
  intro r
  obtain ⟨y,⟨dy,by',my⟩,g⟩ := witness r
  rcases lt_trichotomy y x with lt|rfl|gt
  · exact (my (x+1) (by omega) (by omega) dv).elim
  · have h1 := (reload p q l r).plus g
    have h2 := h1.plus (seek pos (by omega) _ _)
    have h3 := h2.plus (oneMark (p+q+2) (false::l) (true::true::false::false::r))
    exact h3.plus (reset (by omega : 3≤p+q+2) _ _)
  exact (maximal (y+1) (by omega) (by omega) dy).elim

theorem success (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (more r)) (point (p+q+1) 3 l r) := by
  obtain ⟨x,_,_,_,_,g⟩ := transfer hq.two_le he l
  exact ⟨_,by unfold bothTime transferTime;omega,fun r => (doublePrime hp hq _ _).plus (g r)⟩

end TM17.Orbit17
#print axioms TM17.Orbit17.leftComposite
#print axioms TM17.Orbit17.rightComposite
#print axioms TM17.Orbit17.edge
#print axioms TM17.Orbit17.success
