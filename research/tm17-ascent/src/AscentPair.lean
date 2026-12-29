import AscentCore
/-!
The left candidate is encoded by two runs of ones separated by a zero,
the right candidate by one run. The exterior on both sides is blank.
The right launch and the left-composite descent adapt CascadeCore and
CascadeDown, now with a two-cell left turn and no right guard.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Ascent
open Split (testTime mark)
variable {n p q a : ℕ}

def focus (p : ℕ) (r : Bits) : Tape 17 :=
  R 1 (one (p-1) [false,true,false,false]) (false::r)

def pair (p q : ℕ) := focus p (one (q+1) [])

theorem boot : Go board 46 (vacant 0) (pair 3 3) := by unfold Go; decide +kernel

theorem start : run board (blank 0) 46=some (view (pair 3 3)) := by
  rw [← view_vacant]
  exact iterate_sound boot

theorem left (hp : 2≤p) (q : ℕ) :
    Go board (testTime p) (pair p q) (gate p (mark p) [false] (one (q+1) [])) := by
  have g := (test hp [false] (one (q+1) [])).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

def west (p : ℕ) := one (p+1) [false,false]

theorem rightEntry (p : ℕ) (hq : 2≤q) :
    Go board (q+4) (gate p 0 [false] (one (q+1) []))
      (trial (q-2) 0 (west p) []) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::true::false::west p
  have enter : Go board 6 (gate p 0 [false] (one (e+2+1) []))
      (R 1 (true::x) (one e [])) := rfl
  have sweep := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    e (true::x) []
  rw [rep_push] at sweep
  exact (enter.plus sweep).time (by omega)

def bothTime (p q : ℕ) := testTime p+(q+4)+testTime q

theorem right (hp : p.Prime) (hq : 2≤q) :
    Go board (bothTime p q) (pair p q) (gate q (mark q) (west p) []) := by
  have g := left hp.two_le q
  rw [(test hp.two_le [] []).1.zero.mpr hp] at g
  exact (g.plus (rightEntry p hq)).plus (test hq _ _).2

def scan (n : ℕ) (l r : Bits) := R (k:=17) 4 (one (n+1) (false::l)) (false::r)
def returning (n : ℕ) (l r : Bits) := L (k:=17) 14 (one n (false::l)) (false::r)

theorem locate (ha : a+1≤n) (l r : Bits) :
    Go board (a+1) (gate n (a+1) l r) (scan n l r) := by
  let x := one (n-(a+1)+1) (false::l)
  have shift : Go board 1 (gate n (a+1) l r)
      (R 4 (true::x) (one a (false::r))) := rfl
  have sweep := Go.sweepR (show act board 4 true=some (true,true,4) from rfl)
    a (true::x) (false::r)
  change Go board _ _ (R 4 (one a (one (n-(a+1)+1+1) (false::l))) _) at sweep
  unfold one at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)

theorem moveBack (n : ℕ) (l r : Bits) :
    Go board 2 (scan n l r) (returning n l (true::r)) := rfl

theorem sweep (hn : 1≤n) (l r : Bits) :
    Go board n (returning n l r) (L 9 (false::l) (one n (false::r))) := by
  obtain ⟨u,rfl⟩ : ∃ u,n=u+1 := ⟨n-1,by omega⟩
  have init : Go board 1 (returning (u+1) l r)
      (L 9 (one u (false::l)) (true::false::r)) := rfl
  have path := Go.sweepL (show act board 9 true=some (true,false,9) from rfl)
    u (false::l) (true::false::r)
  rw [rep_push] at path
  exact (init.plus path).time (by omega)

theorem home (hn : 3≤n) (r : Bits) :
    Go board (n+5) (L 9 [false,false] (one n (false::r))) (focus (n-1) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  let x : Bits := [false,true,false,false]
  have turn : Go board 7 (L 9 [false,false] (one (k+3) (false::r)))
      (R 1 x (one (k+1) (false::r))) := rfl
  have back := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    (k+1) x (false::r)
  exact (turn.plus back).time (by omega)

def downTime (p : ℕ) := testTime p+mark p+2+p+(p+5)

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) :
    Go board (downTime p) (pair p q) (pair (p-1) (q+1)) := by
  have m := (test (by omega : 2≤p) [] []).1
  have nz : mark p≠0 := fun h => bad (m.zero.mp h)
  have := m.proper
  obtain ⟨u,hu⟩ : ∃ u,mark p=u+1 := ⟨mark p-1,by omega⟩
  have g := left (by omega : 2≤p) q
  unfold downTime
  rw [hu] at g ⊢
  let r := one (q+1) []
  have path := (g.plus (locate (by omega) [false] r)).plus (moveBack p [false] r)
  exact (path.plus (sweep (by omega) _ _)).plus (home hp _)

end TM17.Ascent
#print axioms TM17.Ascent.start
#print axioms TM17.Ascent.left
#print axioms TM17.Ascent.right
#print axioms TM17.Ascent.leftComposite
