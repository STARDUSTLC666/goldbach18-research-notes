import AscentPair
/-!
On the right, the machine erases the old divider and rebuilds a full
trial from the original left boundary. The good branch adds four to
the row. The right-composite branch instead loses the divider, does
not retry the same row and can reach the two exceptional exits below.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Ascent
open Split (mark testTime)
variable {n p q : ℕ}

theorem splice (p q : ℕ) (r : Bits) :
    Go board (p+2)
      (L 9 (false::west p) (one q (false::r)))
      (L 9 [false,false] (one (p+q+2) (false::r))) := by
  let y := one q (false::r)
  have start : Go board 2 (L 9 (false::west p) y)
      (L 9 (one p [false,false]) (true::true::y)) := rfl
  have back := Go.sweepL (show act board 9 true=some (true,false,9) from rfl)
    p [false,false] (true::true::y)
  change Go board _ _ (L 9 [false,false] (one p (one (q+2) (false::r)))) at back
  unfold one at back
  rw [rep_add] at back
  exact (start.plus back).time (by omega)

theorem join (hp : 2≤p) (hq : 2≤q) (r : Bits) :
    Go board (2*(p+q)+9) (returning q (west p) r) (focus (p+q+1) r) := by
  have g := (sweep (by omega : 1≤q) (west p) r).plus (splice p q r)
  exact (g.plus (home (by omega : 3≤p+q+2) r)).time (by omega)

theorem grow (p : ℕ) (hq : 2≤q) :
    Go board 10 (gate q 0 (west p) []) (returning q (west p) (one 4 [])) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  rfl

def upTime (p q : ℕ) := bothTime p q+10+(2*(p+q)+9)

theorem cross (hp : p.Prime) (hq : q.Prime) :
    Go board (upTime p q) (pair p q) (pair (p+q+1) 3) := by
  have g := right hp hq.two_le
  rw [(test hq.two_le [] []).1.zero.mpr hq] at g
  exact (g.plus (grow p hq.two_le)).plus (join hp.two_le hq.two_le _)

def missTime (p q : ℕ) := bothTime p q+mark q+2+(2*(p+q)+9)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    Go board (missTime p q) (pair p q) (pair (p+q+1) 0) := by
  have m := (test hq [] []).1
  have nz : mark q≠0 := fun h => bad (m.zero.mp h)
  have := m.proper
  obtain ⟨u,hu⟩ : ∃ u,mark q=u+1 := ⟨mark q-1,by omega⟩
  have g := right hp hq
  unfold missTime
  rw [hu] at g ⊢
  have path := (g.plus (locate (by omega) (west p) [])).plus (moveBack q (west p) [])
  exact path.plus (join hp.two_le hq _)

def endZero (p : ℕ) := R (k:=17) 11 (true::false::west p) []
def endOne (p : ℕ) := R (k:=17) 5 (false::true::false::west p) []

theorem zeroExit (hp : p.Prime) :
    Go board (testTime p+2) (pair p 0) (endZero p) := by
  have h := left hp.two_le 0
  rw [(test hp.two_le [] []).1.zero.mpr hp] at h
  exact h.plus (by unfold Go;rfl)

theorem oneExit (hp : p.Prime) :
    Go board (testTime p+3) (pair p 1) (endOne p) := by
  have h := left hp.two_le 1
  rw [(test hp.two_le [] []).1.zero.mpr hp] at h
  exact h.plus (by unfold Go;rfl)

theorem rayZero (p t : ℕ) :
    Go board t (endZero p) (R 11 (zero t (true::false::west p)) []) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih.plus (by unfold Go;rfl)

theorem rayOne (p t : ℕ) :
    Go board t (endOne p) (R 5 (one t (false::true::false::west p)) []) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih.plus (by unfold Go;rfl)

end TM17.Ascent
#print axioms TM17.Ascent.grow
#print axioms TM17.Ascent.cross
#print axioms TM17.Ascent.rightComposite
#print axioms TM17.Ascent.zeroExit
#print axioms TM17.Ascent.oneExit
#print axioms TM17.Ascent.rayOne
