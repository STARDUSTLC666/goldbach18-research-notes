import ShuttleCore
/-! One fixed 17-state table. Both composite cases return to the
same lower input, preserving arbitrary left and right outside words. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Shuttle
open Split (mark testTime)
variable {a n p q : ℕ}

def scan (n : ℕ) (l r : Bits) := R (k:=17) 4 (zero (n+1) (true::l)) (true::r)
def returnWord (p : ℕ) (l r : Bits) := L (k:=17) 9 (zero p (true::l)) (true::r)
def focus (p : ℕ) (l r : Bits) := R (k:=17) 1 (zero (p-1) (true::false::true::l)) (true::r)
def ready (p q : ℕ) (l r : Bits) := scan q (zero (p+1) (true::l)) (true::true::false::r)

theorem locate (ha : a+1 ≤ n) (l r : Bits) :
    Track (a+1) (gate n (a+1) l r) (scan n l r) := by
  let x := zero (n-(a+1)+1) (true::l)
  have shift : Track 1 (gate n (a+1) l r)
      (R 4 (false::x) (zero a (true::r))) := rfl
  have sweep := Track.sweepR (show act table 4 false=some (false,true,4) from rfl) (by decide)
    a (false::x) (true::r)
  change Track _ _ (R 4 (zero a (zero (n-(a+1)+1+1) (true::l))) _) at sweep
  unfold zero at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)

theorem skipMiddle (p q : ℕ) (l r : Bits) :
    Track (q+2) (scan p l (zero (q+1) (true::true::true::false::r))) (ready p q l r) := by
  let x := true::zero (p+1) (true::l)
  let y := true::true::true::false::r
  have start : Track 2 (scan p l (zero (q+1) y)) (R 4 (false::x) (zero q y)) := rfl
  have g := Track.sweepR (show act table 4 false=some (false,true,4) from rfl) (by decide) q (false::x) y
  rw [rep_push] at g
  exact (start.plus g).time (by omega)

theorem terminal (p q : ℕ) (l r : Bits) :
    Track (q+8) (ready p q l r)
      (returnWord p l (zero (q+2) (true::true::true::false::r))) := by
  let x := true::zero (p+1) (true::l)
  let y := true::true::true::false::r
  have turn : Track 5 (ready p q l r) (L 15 (zero (q+1) x) y) := rfl
  have sweep := Track.sweepL (show act table 15 false=some (false,false,15) from rfl) (by decide)
    (q+1) x y
  have shift : Track 2 (L 15 x (zero (q+1) y)) (returnWord p l (zero (q+2) y)) := rfl
  exact ((turn.plus sweep).plus shift).time (by omega)

theorem reset (hp : 2≤p) (l r : Bits) :
    Track (2*p+1) (returnWord p l r) (focus (p-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  have sweep := Track.sweepL (show act table 9 false=some (false,false,9) from rfl) (by decide)
    (k+2) (true::l) (true::r)
  have turn : Track 3 (L 9 (true::l) (zero (k+2) (true::r)))
      (R 1 (true::false::true::l) (zero k (true::r))) := rfl
  have home := Track.sweepR (show act table 1 false=some (false,true,1) from rfl) (by decide)
    k (true::false::true::l) (true::r)
  exact ((sweep.plus turn).plus home).time (by omega)

theorem finish (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Track (q+8+(2*p+1)) (ready p q l r) (pair (p-1) (q+1) l r) :=
  (terminal p q l r).plus (reset hp _ _)

def leftTime (p q : ℕ) := testTime p + mark p + (q+2) + (q+8+(2*p+1))
def bothTime (p q : ℕ) := testTime p + (q+2) + testTime q
def rightTime (p q : ℕ) := bothTime p q + mark q + (q+8+(2*p+1))

theorem advance (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Track (mark n) (gate n (mark n) l r) (scan n l r) := by
  have f := (test hn l r).1
  have nz : mark n ≠ 0 := fun h => bad (f.zero.mp h)
  have lt := f.proper
  obtain ⟨a,eq⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
  rw [eq]
  exact locate (by omega) l r

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Track (leftTime p q) (pair p q l r) (pair (p-1) (q+1) l r) :=
  (((left hp q l r).plus (advance hp bad _ _)).plus (skipMiddle p q l r)).plus (finish hp q l r)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Track (rightTime p q) (pair p q l r) (pair (p-1) (q+1) l r) :=
  ((right hp hq l r).plus (advance hq bad _ _)).plus (finish hp.two_le q l r)

def report (p q : ℕ) (l r : Bits) :=
  gate q 0 (zero (p+1) (true::l)) (true::true::false::r)

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Track (bothTime p q) (pair p q l r) (report p q l r) := by
  have h := right hp hq.two_le l r
  rw [(test hq.two_le l r).1.zero.mpr hq] at h
  exact h

theorem reject (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    ∃ t, 0<t ∧ Track t (pair p q l r) (pair (p-1) (q+1) l r) := by
  by_cases a : p.Prime
  · exact ⟨rightTime p q,by unfold rightTime;omega,rightComposite a hq (fun b => bad ⟨a,b⟩) l r⟩
  exact ⟨leftTime p q,by unfold leftTime;omega,leftComposite hp a q l r⟩

end TM17.Shuttle
#print axioms TM17.Shuttle.leftComposite
#print axioms TM17.Shuttle.rightComposite
#print axioms TM17.Shuttle.doublePrime
#print axioms TM17.Shuttle.reject
