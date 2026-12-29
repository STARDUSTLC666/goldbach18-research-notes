import OverlapCore
/-!
The encoded right run contains q−1 ones. A successful trial of p
moves the guard two positions to the left, creating a complete trial of q.
The J sweep recognizes the middle by the presence of a preceding one.
Adapted from LadderPair and BeaconStep.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Overlap
open Split (mark testTime trialCost)
variable {p q n a : ℕ}

def focus (p : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (one (p-1) (false::true::false::l)) (false::r)
def pair (p q : ℕ) (l r : Bits) :=
  focus p (false::l) (one (q-1) (false::false::r))
def west (p : ℕ) (l : Bits) := one (p-1) (false::false::l)

theorem primeTest (hp : 2≤p) (l r : Bits) :
    Go board (testTime p) (focus p l r) (gate p (mark p) l r) := by
  have g := (test hp l r).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem left (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go board (testTime p) (pair p q l r)
      (gate p (mark p) (false::l) (one (q-1) (false::false::r))) :=
  primeTest hp _ _

theorem rightEntry (hp : 2≤p) (hq : 2≤q) (l r : Bits) :
    Go board (q+8) (gate p 0 (false::l) (one (q-1) (false::false::r)))
      (focus q (west p l) (false::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,p=i+2 := ⟨p-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,q=j+2 := ⟨q-2,by omega⟩
  let x := false::true::false::west (i+2) l
  have start : Go board 9 (gate (i+2) 0 (false::l) (one (j+1) (false::false::r)))
      (R 1 x (one (j+1) (false::false::r))) := rfl
  have sweep := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    (j+1) x (false::false::r)
  exact (start.plus sweep).time (by omega)

def bothTime (p q : ℕ) := testTime p+(q+8)+testTime q

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go board (bothTime p q) (pair p q l r)
      (gate q (mark q) (west p l) (false::r)) := by
  have g := left hp.two_le q l r
  rw [(test hp.two_le [] []).1.zero.mpr hp] at g
  exact (g.plus (rightEntry hp.two_le hq l r)).plus (primeTest hq _ _)

def scan (n : ℕ) (l r : Bits) := R (k:=17) 10 (one (n+1) (false::l)) (false::r)
def returning (p : ℕ) (l r : Bits) := L (k:=17) 9 (one p (false::l)) (false::r)

theorem locate (ha : a+1≤n) (l r : Bits) :
    Go board (a+1) (gate n (a+1) l r) (scan n l r) := by
  let x := one (n-(a+1)+1) (false::l)
  have shift : Go board 1 (gate n (a+1) l r)
      (R 10 (true::x) (one a (false::r))) := rfl
  have sweep := Go.sweepR (show act board 10 true=some (true,true,10) from rfl)
    a (true::x) (false::r)
  change Go board _ _ (R 10 (one a (one (n-(a+1)+1+1) (false::l))) _) at sweep
  unfold one at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)

theorem moveBack (n : ℕ) (l r : Bits) :
    Go board 4 (scan n l (true::r)) (returning n l (true::true::r)) := rfl

theorem home (hn : 3≤n) (l r : Bits) :
    Go board (2*n+5) (returning n (false::l) r) (focus (n-1) (false::l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  have sweep := Go.sweepL (show act board 9 true=some (true,false,9) from rfl)
    (k+3) (false::false::l) (false::r)
  let x := false::true::false::false::l
  have turn : Go board 7 (L 9 (false::false::l) (one (k+3) (false::r)))
      (R 1 x (one (k+1) (false::r))) := rfl
  have back := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    (k+1) x (false::r)
  exact ((sweep.plus turn).plus back).time (by omega)

theorem bounce (hn : 3≤n) (pos : 0<a) (bd : a≤n) (l r : Bits) :
    Go board (a+2*n+9) (gate n a (false::l) (true::r))
      (focus (n-1) (false::l) (true::true::r)) := by
  obtain ⟨u,rfl⟩ : ∃ u,a=u+1 := ⟨a-1,by omega⟩
  exact (((locate bd _ _).plus (moveBack n (false::l) r)).plus (home hn l _)).time (by omega)

def leftTime (p : ℕ) := testTime p+(mark p+2*p+9)

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (hq : 2≤q) (l r : Bits) :
    Go board (leftTime p) (pair p q l r) (pair (p-1) (q+1) l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+2 := ⟨q-2,by omega⟩
  have m := (test (by omega : 2≤p) l r).1
  have nz : mark p≠0 := fun h => bad (m.zero.mp h)
  have := m.proper
  exact (left (by omega : 2≤p) (i+2) l r).plus (bounce hp (by omega) (by omega) l _)

theorem around (p q : ℕ) (l r : Bits) :
    Go board (4+q+2) (scan q (one (p+1) (false::false::l)) (false::r))
      (returning p (false::l) (one (q+2) (false::false::r))) := by
  let x := false::one (p+1) (false::false::l)
  let y := true::false::false::r
  have enter : Go board 4 (scan q (one (p+1) (false::false::l)) (false::r))
      (L 9 (one q x) y) := rfl
  have scanJ := Go.sweepL (show act board 9 true=some (true,false,9) from rfl) q x y
  unfold y at scanJ
  rw [rep_push] at scanJ
  have turn : Go board 2 (L 9 x (one (q+1) (false::false::r)))
      (returning p (false::l) (one (q+2) (false::false::r))) := rfl
  exact (enter.plus scanJ).plus turn

def rightTime (p q : ℕ) := bothTime p q + mark q + (4+q+2) + (2*(p-2)+5)

theorem rightComposite (large : 5≤p) (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime)
    (l r : Bits) :
    Go board (rightTime p q) (pair p q l r) (pair (p-3) (q+3) l r) := by
  have m := (test hq l r).1
  have nz : mark q≠0 := fun h => bad (m.zero.mp h)
  have := m.proper
  have g := right hp hq l r
  unfold west at g
  rw [show p-1=p-2+1 by omega] at g
  obtain ⟨u,e⟩ : ∃ u,mark q=u+1 := ⟨mark q-1,by omega⟩
  have a := locate (show u+1≤q by omega) (one (p-2+1) (false::false::l)) (false::r)
  rw [←e] at a
  exact ((g.plus a).plus (around (p-2) q l r)).plus (home (by omega : 3≤p-2) l _)

def upTime (p q : ℕ) := bothTime p q+2+trialCost q (p-2)+(cap (p+q) q+2*(p+q)+9)

theorem cross (hp : p.Prime) (hq : q.Prime) (he : 2∣p+q) (l r : Bits) :
    Go board (upTime p q) (pair p q l (false::false::r)) (pair (p+q-1) 3 l r) := by
  have sp := hp.two_le
  have sq := hq.two_le
  have g := right hp sq l (false::false::r)
  rw [(test sq [] []).1.zero.mpr hq] at g
  have move : Go board 2 (gate q 0 (west p l) (false::false::false::r))
      (trial q (p-2) (false::l) (true::false::false::r)) := by
    unfold west trial
    rw [show p-1=p-2+1 by omega]
    rfl
  obtain ⟨a,⟨dv,bd,high⟩,gateOut⟩ :=
    bounded q (p-2) (p+q) (by omega) (false::l) (true::false::false::r)
  have pos : 0<a := by
    by_contra! bad
    exact high 2 (by omega) (by omega) he
  rw [upTime,capUnique dv bd high]
  exact ((g.plus move).plus gateOut).plus (bounce (by omega) pos (by omega) l _)

end TM17.Overlap
#print axioms TM17.Overlap.left
#print axioms TM17.Overlap.right
#print axioms TM17.Overlap.leftComposite
#print axioms TM17.Overlap.rightComposite
#print axioms TM17.Overlap.cross
