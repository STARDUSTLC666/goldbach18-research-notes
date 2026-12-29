import HatchCarry
/-! R89. Rewind overlaps the D1 branch of both trial gates.
The paired zeros allow D0 to use P0 equally for the leading sentinel
and for a successful left test. Adapted from R85 NextReturn. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Hatch
open Split (mark testTime)
variable {a n p q : ℕ}

def home (p q : ℕ) (l r : Bits) : Tape 17 :=
  L 3 (false::l) (one (p+1) (false::false::one q (false::r)))

def rewindTime (n a : ℕ) := n-a+2

theorem rewind (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go machine (rewindTime n a) (gate n a l r)
      (L 3 (false::l) (one (n+1) (false::r))) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let m := n-(i+1)+1
  let y := one (i+1) (false::r)
  have g : Go machine 1 (gate n (i+1) l r)
      (L 3 (one m (false::l)) y) := rfl
  have scan := Go.sweepL (show act machine 3 true=some (true,false,3) from rfl)
    m (false::l) y
  unfold y one at scan
  rw [rep_add,show m+(i+1)=n+1 by unfold m;omega] at scan
  exact (g.plus scan).time (by unfold rewindTime m;omega)


theorem cross (p q : ℕ) (l r : Bits) :
    Go machine (p+4)
      (L 3 (false::one (p+1) (false::l)) (one (q+1) (false::r)))
      (home p q l r) := by
  let y := false::false::one q (false::r)
  have start : Go machine 3
      (L 3 (false::one (p+1) (false::l)) (one (q+1) (false::r)))
      (L 3 (one (p+1) (false::l)) y) := rfl
  have scan := Go.sweepL (show act machine 3 true=some (true,false,3) from rfl)
    (p+1) (false::l) y
  exact (start.plus scan).time (by omega)


def pad (k : ℕ) (l : Bits) := zig k (false::l)
def delay (k : ℕ) := fillTime k + 6*k

theorem delayExact (k : ℕ) : delay k = 12*(2^k-1) := by
  have := fillExact k
  unfold delay
  omega

theorem slide (k p q : ℕ) (l r : Bits) :
    Go machine (3+4*k) (home p q (pad k l) r)
      (ctr l (zero (2*k) (one p (false::false::one q (false::r))))) := by
  let y := one p (false::false::one q (false::r))
  have a : Go machine 3 (home p q (pad k l) r)
      (L 3 (zig k (false::l)) (false::false::y)) := rfl
  have path := a.plus (inScan k _ _)
  unfold zero at path
  rw [rep_push,rep_push] at path
  exact path

theorem feed (k p q : ℕ) (l r : Bits) (hp : 0<p) :
    Go machine (p+5)
      (R 14 (zig (k+1) (false::l)) (one (p+1) (false::false::one q (false::r))))
      (point p (q+1) (pad k l) r) := by
  cases p with
  | zero => omega
  | succ p =>
    let x := false::true::false::pad k l
    let y := false::false::one q (false::r)
    have start : Go machine 1
        (R 14 (zig (k+1) (false::l)) (one (p+1+1) y))
        (R 2 x (one (p+1) y)) := rfl
    have scan := Go.sweepR (show act machine 2 true=some (true,true,2) from rfl)
      (p+1) x y
    have last : Go machine 4 (R 2 (one (p+1) x) y)
        (point (p+1) (q+1) (pad k l) r) := rfl
    exact ((start.plus scan).plus last).time (by omega)

theorem retract (hp : 2≤p) (q k : ℕ) (l r : Bits) :
    Go machine (p+10+delay k) (home p q (pad k l) r) (point (p-1) (q+1) (pad k l) r) := by
  obtain ⟨m,rfl⟩ : ∃ m,p=m+2 := ⟨p-2,by omega⟩
  have a := (slide k (m+2) q l r).plus (fill k _ _)
  exact ((a.plus (outPath k _ _)).plus (feed k (m+1) q l r (by omega))).time
    (by unfold delay;omega)

theorem positive (hn : 2≤n) (bad : ¬n.Prime) : 0<mark n ∧ mark n≤n := by
  have f := (test hn [] []).1
  have nz : mark n≠0 := fun e => bad (f.zero.mp e)
  have := f.proper
  omega


def leftTime (p : ℕ) := (testTime p-1) + rewindTime p (mark p) + (p+10)
def rightTime (p q : ℕ) := bothTime p q + rewindTime q (mark q) + (p+4) + (p+10)

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q k : ℕ) (l r : Bits) :
    Go machine (leftTime p+delay k) (point p q (pad k l) r) (point (p-1) (q+1) (pad k l) r) := by
  obtain ⟨nz,bd⟩ := positive hp bad
  exact (((left hp q _ _).plus (rewind nz bd _ _)).plus (retract hp q k l r)).time
    (by unfold leftTime;omega)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (k : ℕ) (l r : Bits) :
    Go machine (rightTime p q+delay k) (point p q (pad k l) r) (point (p-1) (q+1) (pad k l) r) := by
  obtain ⟨nz,bd⟩ := positive hq bad
  have f := (right hp hq (pad k l) r).plus (rewind nz bd _ _)
  exact ((f.plus (cross p q _ r)).plus (retract hp.two_le q k l r)).time
    (by unfold rightTime;omega)

end TM17.Hatch
#print axioms TM17.Hatch.leftComposite
#print axioms TM17.Hatch.rightComposite
