import LadderCore
/-!
A controller starting on the blank tape. The right run always has
one explicit zero after it. Each half of the tape can carry an
arbitrary finite string beyond the encoded pair.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Ladder
open Split (mark)
variable {p q n a : ℕ}

def focus (p : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (one (p-1) (false::true::false::l)) (false::r)
def pair (p q : ℕ) (l r : Bits) := focus p l (one (q+1) (false::r))
def west (p : ℕ) (l : Bits) := one (p+1) (false::l)

theorem boot : Go board 80 (vacant 0) (pair 2 2 [] []) := by unfold Go;decide +kernel

theorem primeTest (hp : 2≤p) (l r : Bits) :
    Go board (testTime p) (focus p l r) (gate p (mark p) l r) := by
  have g := (test hp l r).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem left (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go board (testTime p) (pair p q l r) (gate p (mark p) l (one (q+1) (false::r))) :=
  primeTest hp l _

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go board (q+2) (gate p 0 l (one (q+1) (false::r))) (focus q (west p l) r) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::true::false::west p l
  have enter : Go board 3 (gate p 0 l (one (e+2+1) (false::r)))
      (R 1 x (one (e+1) (false::r))) := rfl
  have sweep := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    (e+1) x (false::r)
  exact (enter.plus sweep).time (by omega)

def bothTime (p q : ℕ) := testTime p+(q+2)+testTime q

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go board (bothTime p q) (pair p q l r) (gate q (mark q) (west p l) r) := by
  have g := left hp.two_le q l r
  rw [(test hp.two_le [] []).1.zero.mpr hp] at g
  exact (g.plus (rightEntry p hq l r)).plus (primeTest hq _ _)

def scan (n : ℕ) (l r : Bits) := R (k:=17) 0 (one (n+1) (false::l)) (false::r)
def returning (p : ℕ) (l r : Bits) := L (k:=17) 9 (one p (false::l)) (false::r)

theorem locate (ha : a+1≤n) (l r : Bits) :
    Go board (a+1) (gate n (a+1) l r) (scan n l r) := by
  let x := one (n-(a+1)+1) (false::l)
  have shift : Go board 1 (gate n (a+1) l r)
      (R 0 (true::x) (one a (false::r))) := rfl
  have sweep := Go.sweepR (show act board 0 true=some (true,true,0) from rfl)
    a (true::x) (false::r)
  change Go board _ _ (R 0 (one a (one (n-(a+1)+1+1) (false::l))) _) at sweep
  unfold one at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)

theorem moveBack (n : ℕ) (l r : Bits) :
    Go board 2 (scan n l r) (returning n l (true::r)) := rfl

theorem home (hn : 3≤n) (l r : Bits) :
    Go board (2*n+1) (returning n l r) (focus (n-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  have sweep := Go.sweepL (show act board 9 true=some (true,false,9) from rfl)
    (k+3) (false::l) (false::r)
  let x := false::true::false::l
  have turn : Go board 3 (L 9 (false::l) (one (k+3) (false::r)))
      (R 1 x (one (k+1) (false::r))) := rfl
  have back := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    (k+1) x (false::r)
  exact ((sweep.plus turn).plus back).time (by omega)

theorem bounce (hn : 3≤n) (pos : 0<a) (bd : a≤n) (l r : Bits) :
    Go board (a+2*n+3) (gate n a l r) (focus (n-1) l (true::r)) := by
  obtain ⟨u,rfl⟩ : ∃ u,a=u+1 := ⟨a-1,by omega⟩
  exact (((locate bd l r).plus (moveBack n l r)).plus (home hn _ _)).time (by omega)

def downTime (p : ℕ) := testTime p+(mark p+2*p+3)

theorem lower (hp : 3≤p) (bad : ¬p.Prime) (l r : Bits) :
    Go board (downTime p) (focus p l r) (focus (p-1) l (true::r)) := by
  have m := (test (by omega : 2≤p) l r).1
  have nz : mark p≠0 := fun h => bad (m.zero.mp h)
  have := m.proper
  exact (primeTest (by omega : 2≤p) l r).plus (bounce hp (by omega) (by omega) l r)

theorem leftComposite (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go board (downTime p) (pair p q l r) (pair (p-1) (q+1) l r) :=
  lower hp bad l _

/-- At q=1 the newly placed bit is adjacent to the endpoint.
M and C see the opposite predecessor compared with an ordinary wrap. -/
theorem shortTurn (p : ℕ) (l r : Bits) :
    Go board 6 (gate p 0 l (one 2 (false::r))) (scan p l (one 2 (false::r))) := rfl

def skipTime (p : ℕ) :=
  if p.Prime then testTime p+2*p+9 else downTime p

theorem skipOne (hp : 3≤p) (l r : Bits) :
    Go board (skipTime p) (pair p 1 l r) (pair (p-1) 2 l r) := by
  rw [skipTime]
  split
  · rename_i pr
    have g := left pr.two_le 1 l r
    rw [(test pr.two_le l r).1.zero.mpr pr] at g
    have path := (g.plus (shortTurn p l r)).plus (moveBack p l _)
    exact (path.plus (home hp _ _)).time (by omega)
  · exact leftComposite hp (by assumption) 1 l r

end TM17.Ladder
#print axioms TM17.Ladder.boot
#print axioms TM17.Ladder.right
#print axioms TM17.Ladder.leftComposite
#print axioms TM17.Ladder.shortTurn
#print axioms TM17.Ladder.skipOne
