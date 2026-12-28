import PeriodCore
/-! Guard-controlled descent and reuse of the full interval.
The left-marker restoration is adapted from RelayGuard. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Period
open Split (mark testTime trialCost)
abbrev liveJ : Hole := some (true,true,8)
abbrev machine := table liveJ
abbrev cut := table none
variable (o : Hole)
variable {a n p q : ℕ}

def shoulder (n : ℕ) (l r : Bits) := L (k:=17) 15 (true::l) (zero (n+1) (true::r))
def returnWord (p : ℕ) (l r : Bits) := L (k:=17) 9 (zero p (true::l)) (true::r)
def focus (p : ℕ) (l r : Bits) := R (k:=17) 1 (zero (p-1) (true::false::true::l)) (true::r)

/-- Stop at the nearest marker to the left, not the one to the right. -/
theorem retreat (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go (table o) (n+2-a) (gate n a l r) (shoulder n l r) := by
  obtain ⟨a,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  let k := n-(a+1)+1
  let y := zero (a+1) (true::r)
  have shift : Go (table o) 1 (gate n (a+1) l r)
      (L 15 (zero k (true::l)) y) := rfl
  have sweep := Go.sweepL (show act (table o) 15 false=some (false,false,15) from rfl)
    k (true::l) y
  unfold y zero at sweep
  rw [rep_add,show k+(a+1)=n+1 by unfold k; omega] at sweep
  exact (shift.plus sweep).time (by unfold k; omega)

/-- A double 1 indicates the left guard. Restore the erased bit,
scan to the middle and shift it one place left. -/
theorem guard (n : ℕ) (l r : Bits) :
    Go (table o) (n+6) (shoulder n (true::l) r)
      (returnWord n (true::l) (false::r)) := by
  let x := true::true::l
  have turn : Go (table o) 3 (shoulder n (true::l) r)
      (R 4 x (zero (n+1) (true::r))) := rfl
  have seek := Go.sweepR (show act (table o) 4 false=some (false,true,4) from rfl)
    (n+1) x (true::r)
  have slide : Go (table o) 2 (R 4 (zero (n+1) x) (true::r))
      (returnWord n (true::l) (false::r)) := rfl
  exact ((turn.plus seek).plus slide).time (by omega)

/-- A single 1 is already the middle marker. -/
theorem single (p q : ℕ) (l r : Bits) :
    Go (table o) 2 (shoulder q (zero (p+1) (true::l)) r)
      (returnWord p l (zero (q+2) (true::r))) := rfl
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


def leftTime (p : ℕ) := testTime p + (p+2-mark p) + (p+6) + (2*p+3)
def bothTime (p q : ℕ) := testTime p + (q+4) + testTime q
def rightTime (p q : ℕ) := bothTime p q + (q+2-mark q) + 2 + (2*p+3)
def point (p q : ℕ) (l r : Bits) := pair p q (true::l) r
def accepted (p q : ℕ) (l r : Bits) := gate q 0 (zero (p+1) (true::true::l)) (true::r)

theorem advance (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go (table o) (n+2-mark n) (gate n (mark n) l r) (shoulder n l r) := by
  have f := (test o hn l r).1
  have z : mark n ≠ 0 := fun h => bad (f.zero.mp h)
  have lt := f.proper
  exact retreat o (by omega) (by omega) l r

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go machine (leftTime p) (point p q l r) (point (p-1) (q+1) l r) :=
  (((left liveJ (by omega : 2≤p) q (true::l) r).plus (advance liveJ (by omega : 2≤p) bad _ _)).plus
    (guard liveJ p l _)).plus (reset hp _ _)

theorem rightComposite (large : 3≤p) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (rightTime p q) (point p q l r) (point (p-1) (q+1) l r) :=
  (((right liveJ hp hq (true::l) r).plus (advance liveJ hq bad _ _)).plus
    (single liveJ p q (true::l) _)).plus (reset large _ _)

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r) (accepted p q l r) := by
  have h := right liveJ hp hq.two_le (true::l) r
  rw [(test liveJ hq.two_le l r).1.zero.mpr hq] at h
  exact h

def more (r : Bits) := false::false::true::true::r

theorem reload (p q : ℕ) (l r : Bits) :
    Go (table o) 2 (accepted p q l r)
      (trial q p (true::l) (false::r)) := rfl

def transferTime (p q x : ℕ) :=
  2 + trialCost q p + (p+q+2+2-x) + (p+q+2+6) + (2*(p+q+2)+3)

/-- Four fixed bits suffice to enter a complete trial on the next row. -/
theorem transfer (hq : 2≤q) (he : 2 ∣ p+q) (l r : Bits) :
    ∃ x, 0<x ∧ x≤q ∧ x+1 ∣ p+q+2 ∧
      (∀ d, x+1<d → d≤q+1 → ¬d ∣ p+q+2) ∧
      Go machine (transferTime p q x) (accepted p q l (more r))
        (point (p+q+1) 3 l r) := by
  obtain ⟨x,⟨dv,bd,maximal⟩,g⟩ :=
    bounded liveJ q p (p+q+2) (by omega) (true::l) (false::more r)
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) (by omega)
  have h1 := (reload liveJ p q l (more r)).plus g
  have h2 := h1.plus (retreat liveJ pos (by omega) _ _)
  have h3 := h2.plus (guard liveJ (p+q+2) l _)
  have h4 := h3.plus (reset (by omega : 3≤p+q+2) _ _)
  exact ⟨x,pos,bd,dv,maximal,h4⟩

theorem next (hp : p.Prime) (hq : q.Prime) (he : 2 ∣ p+q) (l r : Bits) :
    ∃ t, 0<t ∧ Go machine t (point p q l (more r)) (point (p+q+1) 3 l r) := by
  obtain ⟨x,_,_,_,_,g⟩ := transfer hq.two_le he l r
  exact ⟨_,by unfold bothTime transferTime; omega,(doublePrime hp hq _ _).plus g⟩

end TM17.Period
#print axioms TM17.Period.leftComposite
#print axioms TM17.Period.rightComposite
#print axioms TM17.Period.transfer
#print axioms TM17.Period.next
