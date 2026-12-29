import OrbitCore
/-! A failed left test moves one cell from the first number to the second.
On success the left boundary moves one cell to the right. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
namespace TM17.Orbit
open Split (mark)
variable {p q a : ℕ}

def leftTime (p : ℕ) := leftCost p+(mark p+2+p)
def rightTime (p q : ℕ) := bothCost p q+(mark q+2+q+5*(p+1))
def passTime (p q : ℕ) := bothCost p q+(7+(q-1)+5*(p+1))

theorem stepLeft (hp : 2≤p) (ha : 0<a) (le : a≤p) (q : ℕ) (l : Bits) :
    Go table (a+2+p) (gate p a (false::l) (one (q+1) []))
      (entry (p-1) (q+1) l) := by
  let x := false::false::l
  let y := false::one (q+2) []
  have shift : Go table 2 (R 4 (one (p+1) x) (false::one (q+1) []))
      (L 15 (one p x) y) := rfl
  have rev := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    p x y
  unfold entry front
  rw [show p-1+1=p by omega]
  exact ((toEnd ha le (false::l) (one (q+1) [])).plus shift).plus rev

theorem stepRight (p : ℕ) (ha : 0<a) (le : a≤q) (l : Bits) :
    Go table (a+2+q+5*(p+1)) (gate q a (back p l) [])
      (entry (p+q) 0 (false::l)) := by
  let x := false::back p l
  let y : Bits := [false,true]
  have shift : Go table 2 (R 4 (one (q+1) x) [false])
      (L 15 (one q x) y) := rfl
  have rev := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    q x y
  have merge := erase (p+1) (false::false::l) (one q y)
  unfold one at merge
  rw [rep_add,show p+1+q=p+q+1 by omega] at merge
  exact (((toEnd ha le (back p l) []).plus shift).plus rev).plus merge

theorem stepBoth (p : ℕ) (hq : 2≤q) (l : Bits) :
    Go table (7+(q-1)+5*(p+1)) (gate q 0 (back p l) [])
      (entry (p+q-1) 3 (false::l)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::back p l
  let y : Bits := [false,true,true,true,true]
  have extend : Go table 7 (gate (e+2) 0 (back p l) [])
      (L 15 (one (e+1) x) y) := rfl
  have rev := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    (e+1) x y
  have merge := erase (p+1) (false::false::l) (one (e+1) y)
  unfold one at merge
  rw [rep_add,show p+1+(e+1)=p+(e+2)-1+1 by omega] at merge
  exact (extend.plus rev).plus merge

theorem leftFail (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    run table (input p q) (leftTime p) = some (input (p-1) (q+1)) := by
  obtain ⟨ha,le⟩ := positive hp bad
  exact iterate_sound ((left hp [] (one (q+1) [])).plus (stepLeft hp ha le q []))

theorem rightFail (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    run table (input p q) (rightTime p q) = some (input (p+q) 0) := by
  obtain ⟨ha,le⟩ := positive hq bad
  rw [←fresh (p+q) 0]
  exact iterate_sound ((right hp hq []).plus (stepRight p ha le []))

theorem accept (hp : p.Prime) (hq : q.Prime) :
    run table (input p q) (passTime p q) = some (input (p+q-1) 3) := by
  have path := right hp hq.two_le []
  rw [(test hq.two_le [] []).1.zero.mpr hq] at path
  rw [←fresh (p+q-1) 3]
  exact iterate_sound (path.plus (stepBoth p hq.two_le []))

end TM17.Orbit
#print axioms TM17.Orbit.leftFail
#print axioms TM17.Orbit.rightFail
#print axioms TM17.Orbit.accept
