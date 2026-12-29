import TurnExit
/-! A common finite certificate for both assignments up to (89,9).
For the sensor, the certificate is independent of E0 and distinguishes
a prepared true halt from a blank-tape jump to (99,4). -/
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 60000
namespace TM17.Turn.Branch
open Split (testTime mark)
variable (d : Bool) (e : Hole)

def liftTime (d : Bool) (p q : ℕ) :=
  if d then Sensor.cost p q (Sensor.selected (p+q) (q-2)) else Direct.cost p q

theorem advanceLift {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (big : 3≤q) (even : 2∣p+q) (l r : Bits) :
    Go (machine d e) (liftTime d p q) (point p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  cases d
  · exact Direct.lift e hp hq l r
  · exact Sensor.exactLift e hp hq big even l r

def update (x : Record) :=
  let p := x.p
  let q := x.q
  if 3≤p ∧ 3≤q ∧ 2∣p+q then
    if p.Prime then
      if q.Prime ∧ 2≤x.padding then
        Record.mk (p+q-1) 3 (x.padding-2) (x.time+liftTime d p q)
      else x
    else Record.mk (p-1) (q+1) x.padding (x.time+(testTime p+(turnCost p (mark p)+extra d)))
  else x

def route : ℕ → Record
  | 0 => if d then ⟨5,3,95,0⟩ else ⟨3,3,92,0⟩
  | n+1 => update d (route n)

theorem progress (x : Record)
    (hx : Go (machine d e) x.time (candidate (route d 0)) (candidate x)) :
    Go (machine d e) (update d x).time (candidate (route d 0)) (candidate (update d x)) := by
  unfold update
  dsimp only
  split
  · rename_i h
    split
    · rename_i hp
      split
      · rename_i hq
        unfold candidate at hx
        rw [show x.padding=x.padding-2+2 by omega] at hx
        exact hx.plus (advanceLift d e hp hq.1 h.2.1 h.2.2 [] (zero (x.padding-2) []))
      · exact hx
    · rename_i bad
      exact hx.plus (skip d e h.1 bad x.q [] (zero x.padding []))
  · exact hx

theorem correct (n : ℕ) :
    Go (machine d e) (route d n).time (candidate (route d 0)) (candidate (route d n)) := by
  induction n with
  | zero => cases d <;> rfl
  | succ _ ih => exact progress d e _ ih

theorem directCount : route false 114=⟨89,9,0,11101692⟩ := by decide +kernel
theorem sensorCount : route true 113=⟨89,9,5,11321602⟩ := by decide +kernel

theorem direct89 : run (direct e) (blank 16) 11101858=some (view (point 89 9 [] [])) := by
  have h := correct false e 114
  rw [directCount] at h
  have start := Direct.load e [] (zero 92 [])
  have init : view (Direct.padded [] (zero 92 []))=blank 16 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc j => exact allZero_zero 4 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 7 (allZero_zero 92 allZero_nil) j
  rw [←init]
  have g := start.plus h
  exact iterate_sound (g.time (m:=11101858) rfl)

theorem sensor89 :
    Go (sensor e) 11321602 (point 5 3 [] (zero 95 [])) (point 89 9 [] (zero 5 [])) := by
  have h := correct true e 113
  rw [sensorCount] at h
  exact h

theorem reported : Go (sensor e) 11728680 (point 5 3 [] (zero 95 []))
      (Sensor.signal 89 9 [] (zero 4 [])) := by
  have h := Sensor.report e (by decide +kernel : Nat.Prime 89) (by decide : 2≤9)
    (by decide +kernel) [] (zero 4 [])
  exact ((sensor89 e).plus h).time (by decide +kernel)

theorem preparedStop :
    ∃ x, run (sensor none) (view (point 5 3 [] (zero 95 []))) 11728680=some x ∧
      step (sensor none) x=none := ⟨_,iterate_sound (reported none),rfl⟩

theorem blankReport :
    run (sensor Sensor.start) (blank 4) 11728778=some (view (Sensor.signal 89 9 [] (zero 4 []))) := by
  have init : view (Sensor.padded [] (zero 95 []))=blank 4 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc j => exact allZero_zero 2 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 11 (allZero_zero 95 allZero_nil) j
  rw [←init]
  have g := (Sensor.load [] (zero 95 [])).plus (reported Sensor.start)
  exact iterate_sound (g.time (m:=11728778) rfl)

theorem blankJump :
    run (sensor Sensor.start) (blank 4) 11738576=some (view (point 99 4 [] [])) := by
  have cost : 11728778+Sensor.jumpCost 89 9=11738576 := by decide +kernel
  rw [←cost,run_add,blankReport,Option.bind_some]
  exact iterate_sound (Sensor.jump (p:=89) (q:=9) (by decide) (by decide) [] [])

end TM17.Turn.Branch
#print axioms TM17.Turn.Branch.direct89
#print axioms TM17.Turn.Branch.preparedStop
#print axioms TM17.Turn.Branch.blankReport
#print axioms TM17.Turn.Branch.blankJump
