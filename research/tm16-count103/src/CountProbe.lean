import ThreeList
/-! A composite gap following a search row is a deterministic rollback.
Each successful ordered decomposition triggers the gap exactly once,
and execution returns to the next candidate instead of the next row. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Three.Count
open Split (testTime mark)
variable {p q n c : ℕ}

def gap (c : ℕ) (r : Bits) := zero (c+1) (true::r)
def extra (c : ℕ) := c+3+restore c
def crossTime (q : ℕ) := 2+(q+1)+1

theorem preload (hc : 2≤c) (l r : Bits) :
    Go table (c+3) (start l (gap c r)) (trial c l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,c=k+2 := ⟨c-2,by omega⟩
  have path : Go table 4 (start l (gap (k+2) r))
      (R 1 (false::false::true::l) (zero (k+1) (true::r))) := rfl
  have scan := Go.sweepR (show act table 1 false=some (true,true,1) from rfl)
    (k+1) (false::false::true::l) (true::r)
  exact (path.plus scan).time (by omega)

theorem bounce (hc : 2≤c) (bad : ¬c.Prime) (l r : Bits) :
    Go table (extra c) (start l (gap c r)) (L 9 l (true::gap c r)) :=
  (preload hc l r).plus (rewind hc bad l r)

theorem cross (q : ℕ) (l r : Bits) :
    Go table (crossTime q)
      (L 9 (gap q l) (true::r)) (L 9 l (true::gap q r)) := by
  have st : Go table 2 (L 9 (gap q l) (true::r)) (L 15 (gap q l) (true::r)) := rfl
  have scan := Go.sweepL (show act table 15 false=some (false,false,15) from rfl)
    (q+1) (true::l) (true::r)
  have last : Go table 1 (L 15 (true::l) (gap q r)) (L 9 l (true::gap q r)) := by
    cases l <;> rfl
  exact (st.plus scan).plus last

def returnTime (p q : ℕ) := crossTime q+crossTime p+2+shift p

theorem reenter (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go table (returnTime p q) (L 9 (certificate p q l) (true::r))
      (point (p-1) (q+1) l r) := by
  have turn : Go table 2 (L 9 (true::l) (true::gap p (gap q r))) (atLeft p q l r) := rfl
  have path := (cross q (back p l) r).plus (cross p (true::l) (gap q r))
  exact (path.plus turn).plus (advance hp q l r)

def issued (p q : ℕ) := probe p q+testTime q+1
def successCost (p q : ℕ) := issued p q+returnTime p q

theorem successful (hc : 2≤c) (bad : ¬c.Prime) (hp : p.Prime) (hq : q.Prime)
    (l r : Bits) :
    Go table (successCost p q+extra c) (point p q l (gap c r))
      (point (p-1) (q+1) l (gap c r)) := by
  have begin := accept hp hq l (gap c r)
  have trail := (begin.plus (bounce hc bad _ r)).plus
    (reenter hp.two_le q l (gap c r))
  exact trail.time (by unfold successCost issued;omega)

def localTime (p q : ℕ) :=
  if p.Prime then if q.Prime then successCost p q else rightCost p q
  else leftCost p

theorem cycle (hc : 2≤c) (bad : ¬c.Prime) (hp : 2≤p) (hq : 2≤q)
    (l r : Bits) :
    Go table (localTime p q + if p.Prime ∧ q.Prime then extra c else 0)
      (point p q l (gap c r)) (point (p-1) (q+1) l (gap c r)) := by
  by_cases a : p.Prime
  · by_cases b : q.Prime
    · simpa [localTime,a,b] using successful hc bad a b l r
    simpa [localTime,a,b] using rightComposite a hq b l (gap c r)
  simpa [localTime,a] using leftComposite hp a q l (gap c r)

end TM17.Three.Count
#print axioms TM17.Three.Count.bounce
#print axioms TM17.Three.Count.successful
#print axioms TM17.Three.Count.cycle
