import NextCore
/-! Preserve the divider for either composite. The output point is
defined immediately after B0. E1 supplies this step directly. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Next
open Split (mark testTime trialCost)
variable {a n p q t : ℕ}

theorem cancel {b x z : Tape 17} (first : Go machine 1 b x) (pos : 0<t)
    (g : Go machine t b z) : Go machine (t-1) x z := by
  have h (u : ℕ) : iterate machine b (1+u)=iterate machine x u := by
    induction u with
    | zero => exact first
    | succ u ih =>
      change (iterate machine b (1+u)).bind _=(iterate machine x u).bind _
      rw [ih]
  unfold Go
  rw [←h,show 1+(t-1)=t by omega]
  exact g

theorem first (p q : ℕ) (l r : Bits) :
    Go machine 1 (pair p q (false::l) r) (point p q l r) := rfl

def home (p q : ℕ) (l r : Bits) : Tape 17 :=
  L 15 (false::false::l) (one (p+1) (false::one (q+1) (false::false::r)))

def rewindTime (n a : ℕ) := n-a+2

theorem rewind (ha : 0<a) (hn : a≤n) (l r : Bits) :
    Go machine (rewindTime n a) (gate n a l r)
      (L 15 (false::l) (one (n+1) (false::r))) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let m := n-(i+1)+1
  let y := one (i+1) (false::r)
  have g : Go machine 1 (gate n (i+1) l r)
      (L 15 (one m (false::l)) y) := rfl
  have scan := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    m (false::l) y
  unfold y one at scan
  rw [rep_add,show m+(i+1)=n+1 by unfold m;omega] at scan
  exact (g.plus scan).time (by unfold rewindTime m;omega)

theorem cross (p q : ℕ) (l r : Bits) :
    Go machine (p+4)
      (L 15 (false::one (p+1) (false::false::l)) (one (q+1) (false::false::r)))
      (home p q l r) := by
  let y := one (q+1) (false::false::r)
  have start : Go machine 3
      (L 15 (false::one (p+1) (false::false::l)) y)
      (L 15 (one (p+1) (false::false::l)) (false::y)) := rfl
  have scan := Go.sweepL (show act machine 15 true=some (true,false,15) from rfl)
    (p+1) (false::false::l) (false::y)
  exact (start.plus scan).time (by omega)

theorem retract (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go machine (p+6) (home p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := false::true::false::false::l
  let y := false::one (q+1) (false::false::r)
  have start : Go machine 5 (home (k+2) q l r)
      (R 2 x (one (k+1) y)) := rfl
  have scan := Go.sweepR (show act machine 2 true=some (true,true,2) from rfl)
    (k+1) x y
  have last : Go machine 2 (R 2 (one (k+1) x) y)
      (point (k+2-1) (q+1) l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

theorem positive (hn : 2≤n) (bad : ¬n.Prime) : 0<mark n ∧ mark n≤n := by
  have f := (test hn [] []).1
  have nz : mark n≠0 := fun e => bad (f.zero.mp e)
  have := f.proper
  omega

def leftTime (p : ℕ) := testTime p + rewindTime p (mark p) + (p+6) - 1
def bothTime (p q : ℕ) := testTime p + (q+6) + testTime q
def rightTime (p q : ℕ) := bothTime p q + rewindTime q (mark q) + (p+4) + (p+6) - 1

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go machine (leftTime p) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨nz,bd⟩ := positive hp bad
  exact cancel (first _ _ _ _) (by omega)
    (((left hp q _ _).plus (rewind nz bd _ _)).plus (retract hp q l r))

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go machine (rightTime p q) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨nz,bd⟩ := positive hq bad
  have f := (right hp hq (false::l) r).plus (rewind nz bd _ _)
  exact cancel (first _ _ _ _) (by unfold bothTime;omega)
    ((f.plus (cross p q l r)).plus (retract hp.two_le q l r))

end TM17.Next
#print axioms TM17.Next.leftComposite
#print axioms TM17.Next.rightComposite
