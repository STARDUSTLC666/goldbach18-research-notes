import Shift41

/-! Exact successful boot traces when a turn leaves one extra mark.
These traces certify only the boot condition. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} (s : Shift M)

def litTurn (t : ℕ) : Prop :=
  ∀ l r : Bits, Go M t
    (R s.qO (false::true::l) (false::false::r))
    (L s.w (true::l) (true::true::true::r))

namespace Trace
variable {t : ℕ}

theorem litH (hj : s.bj = false) (turn : s.litTurn t) :
    Go M (11+t) (L s.qH [] (s.bi::zero 5 [])) (pairTape s.qO 2 2 [] []) := by
  have k0 : act M s.qK false = some (true,true,s.qX) := by simpa [hj] using s.cK0
  have a := Go.stepL s.cH0 [] (s.bi::zero 5 [])
  have b := Go.stepR s.cI0 [] ((!s.bi)::s.bi::zero 5 [])
  have c := Go.stepR s.cA1 [false] (s.bi::zero 5 [])
  have d := Go.stepR s.cA0 [true,false] (zero 5 [])
  have e := Go.stepR k0 [true,true,false] (zero 4 [])
  have f := Go.stepR s.cX0 [true,true,true,false] (zero 3 [])
  have g := turn [true,true,false] [false]
  have h := Go.stepL s.w1 [true,true,false] [true,true,true,false]
  have i := Go.sweepL s.y1 2 [false] [false,true,true,true,false]
  have j := Go.stepL s.y0 [] [true,true,false,true,true,true,false]
  have m := Go.stepR s.cX0 [] [true,true,true,false,true,true,true,false]
  have p := ((((a.plus b).plus c).plus d).plus e).plus f
  have q := ((h.plus i).plus j).plus m
  exact ((p.plus g).plus q).time (by omega)

theorem litB (hj : s.bj = false) (turn : s.litTurn t) :
    Go M (14+t) (R s.qB [false,true] (zero 4 [])) (pairTape s.qO 2 2 [] []) := by
  have m0 : act M s.qM false = some (false,false,s.qG) := by simpa [hj] using s.cM0
  have a := Go.stepL s.cB0 [false,true] (zero 3 [])
  have b := Go.stepL m0 [true] (zero 4 [])
  have c := Go.stepL s.cG1 [] (zero 5 [])
  exact (((a.plus b).plus c).plus (litH s hj turn)).time (by omega)

theorem padded {q : Fin k} {n j : ℕ}
    (g : Go M n (R q [] (zero (j+1) [])) (pairTape s.qO 2 2 [] [])) :
    run M (blank q) n = some (pair s.qO 2 2) := by
  have h := iterate_sound g
  have z : view (R q [] (zero (j+1) [])) = blank q := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc i => exact allZero_nil i
    | ofNat i =>
      cases i with
      | zero => rfl
      | succ i => exact allZero_zero j allZero_nil i
  rw [z,view_pairTape allZero_nil allZero_nil] at h
  exact h

end Trace
open Trace
variable {t : ℕ}

theorem bootH (hi : s.bi = false) (hj : s.bj = false) (turn : s.litTurn t) :
    run M (blank s.qH) (11+t) = some (pair s.qO 2 2) := by
  have a := litH s hj turn
  rw [hi] at a
  exact padded s (j := 6) a

theorem bootL (hi : s.bi = false) (hj : s.bj = false) (turn : s.litTurn t) :
    run M (blank s.qL) (18+t) = some (pair s.qO 2 2) := by
  have l0 : act M s.qL false = some (true,true,s.qF) := by simpa [hi] using s.cL0
  have f0 : act M s.qF false = some (true,false,s.qM) := by simpa [hj] using s.cF0
  have a := Go.stepR l0 [] (zero 5 [])
  have b := Go.stepL f0 [true] (zero 4 [])
  have c := Go.stepR s.cM1 [] (true::zero 4 [])
  have d := Go.stepR s.cC1 [true] (zero 4 [])
  have p := (((a.plus b).plus c).plus d).plus (litB s hj turn)
  exact padded s (j := 5) (p.time (by omega))

theorem bootY (hj : s.bj = false) (turn : s.litTurn t) :
    run M (blank s.qY) (16+t) = some (pair s.qO 2 2) := by
  have n0 : act M s.qN false = some (false,true,s.qB) := by simpa [hj] using s.cN0
  have a := Go.stepR s.cY0 [] (zero 5 [])
  have b := Go.stepR n0 [true] (zero 4 [])
  have p := (a.plus b).plus (litB s hj turn)
  exact padded s (j := 5) (p.time (by omega))

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.bootH
#print axioms Goldbach18.Mirror41.Shift.bootL
#print axioms Goldbach18.Mirror41.Shift.bootY
