import PivotCore
/-! The D1 return path restores an all-ones block ending at the first zero.
The Q sweep selects a full trial or a shift of the divider. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Pivot
open Split (mark testTime)
variable {n a p q : ℕ}
def home (p q : ℕ) (l r : Bits) : Tape 17 :=
  L 9 (true::true::l) (one (p+1) (false::one (q+1) (false::false::r)))
def rewindTime (n a : ℕ) := n-a+2

theorem rewind (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go machine (rewindTime n a) (gate n a l r)
      (L 9 (true::l) (one (n+1) (false::r))) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let m := n-(i+1)+1
  let y := one (i+1) (false::r)
  have u : Go machine 1 (gate n (i+1) l r)
      (L 9 (zero m (true::l)) y) := rfl
  have scan := Go.sweepL (show act machine 9 false=some (true,false,9) from rfl)
    m (true::l) y
  unfold y one at scan
  rw [rep_add,show m+(i+1)=n+1 by unfold m;omega] at scan
  exact (u.plus scan).time (by unfold rewindTime m;omega)

theorem cross (p q : ℕ) (l r : Bits) :
    Go machine (p+2)
      (L 9 (true::zero (p+1) (true::true::l)) (one (q+1) (false::false::r)))
      (home p q l r) := by
  let y := false::one (q+1) (false::false::r)
  have start : Go machine 2
      (L 9 (true::zero (p+1) (true::true::l)) (one (q+1) (false::false::r)))
      (L 9 (zero p (true::true::l)) (true::y)) := rfl
  have scan := Go.sweepL (show act machine 9 false=some (true,false,9) from rfl)
    p (true::true::l) (true::y)
  rw [rep_push] at scan
  exact (start.plus scan).time (by omega)

theorem retract (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go machine (p+7) (home p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := true::false::true::true::l
  let y := false::one (q+1) (false::false::r)
  have start : Go machine 5 (home (k+2) q l r)
      (R 16 x (one (k+1) y)) := rfl
  have scan := Go.sweepR (show act machine 16 true=some (false,true,16) from rfl)
    (k+1) x y
  have last : Go machine 3 (R 16 (zero (k+1) x) y)
      (point (k+2-1) (q+1) l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

theorem positive (hn : 2≤n) (bad : ¬n.Prime) : 0<mark n ∧ mark n≤n := by
  have f := (test hn [] []).1
  have nz : mark n≠0 := fun e => bad (f.zero.mp e)
  have := f.proper
  omega

def leftTime (p : ℕ) := testTime p + rewindTime p (mark p) + (p+7)
def rightTime (p q : ℕ) := bothTime p q + rewindTime q (mark q) + (p+2) + (p+7)

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go machine (leftTime p) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨nz,bd⟩ := positive hp bad
  exact ((left hp q l r).plus (rewind nz bd _ _)).plus (retract hp q l r)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (rightTime p q) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨nz,bd⟩ := positive hq bad
  have f := (right hp hq l r).plus (rewind nz bd _ _)
  exact (f.plus (cross p q l r)).plus (retract hp.two_le q l r)

end TM17.Pivot
#print axioms TM17.Pivot.leftComposite
#print axioms TM17.Pivot.rightComposite
