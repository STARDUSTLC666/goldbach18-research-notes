import Next
import Universal
import StopA
import StopB
import StopC
/-! The first two hundred writes and moves force a halt at the next
read for a partial table, even with completely free input. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
namespace Cut104

def prefix200 := word firstB 16 200

theorem forced16 (m : Machine 16) (h : hole m) (a : Act) :
    ¬ occurs m (prefix200 ++ [a]) := by
  rintro ⟨s,x,go⟩
  unfold prefix200 at go
  obtain ⟨kA,gA,kB,gB,kC,gC,eA,eC⟩ := pinsOK
  cases r : x 3 with
  | true =>
    have c : Covers [] (pin 3 true) x := by
      rw [←r];exact pinCover _ _
    rw [sameWord eA] at go
    obtain ⟨q,_,y,z⟩ := seqLast _ _ _ _ _ _ _ _ c a go gA kA
    exact forbidA m q h z y
  | false =>
    have c := bothPins x
    rw [r] at c
    cases l : x (-5) with
    | false =>
      rw [l] at c
      obtain ⟨q,_,y,z⟩ := seqLast _ _ _ _ _ _ _ _ c a go gB kB
      exact forbidB m q h z y
    | true =>
      rw [l] at c
      rw [sameWord eC] at go
      obtain ⟨q,_,y,z⟩ := seqLast _ _ _ _ _ _ _ _ c a go gC kC
      exact forbidC m q h z y

theorem forced200 {n : ℕ} (le : n ≤ 16) (m : Machine n) (h : hole m) (a : Act) :
    ¬ occurs m (prefix200 ++ [a]) := by
  rintro ⟨s,x,p⟩
  exact forced16 _ (liftHole le m h) a ⟨_,_,liftPlays le m s x _ p⟩

theorem visits32 (m : Machine 16) (s : Fin 16) (x : ℤ → Bool) (a : Act)
    (h : plays m s x (prefix200 ++ [a])) : ∀ q b, Uses m q b s x (prefix200 ++ [a]) := by
  intro q b
  rcases replay h q b with used|again
  · exact used
  exact False.elim (forced16 (remove m q b) ⟨q,b,by simp [remove]⟩ a ⟨s,x,again⟩)

end Cut104
#print axioms Cut104.forced200
#print axioms Cut104.visits32
