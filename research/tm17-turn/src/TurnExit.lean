import TurnDirect
import TurnSensor
/-! Exact selected divisor and jump on the startup version of the
sensor. A right report re-enters division with four trailing ones.
This is the wrong parity for the next row. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
namespace TM17.Turn.Branch.Sensor
open Split (trialCost)

def selected (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if m+2 ∣ n then m+1 else selected n m

theorem identifies {n m a : ℕ} (dvd : a+1∣n) (le : a≤m)
    (mx : ∀ j, a+1<j → j≤m+1 → ¬j∣n) : selected n m=a := by
  induction m with
  | zero => rw [selected];omega
  | succ m ih =>
    rw [selected]
    by_cases same : a=m+1
    · subst a
      exact ite_eq_left dvd
    rw [ite_eq_right (mx (m+2) (by omega) (by omega))]
    exact ih (by omega) (fun j h u => mx j h (by omega))

theorem boundedTurn (e : Hole) (p m : ℕ) (hm : 1≤m) (even : 2∣p+(m+2)) (q : ℕ) (l r : Bits) :
    Go (sensor e) (trialCost m p+(turnCost (p+(m+2)) (selected (p+(m+2)) m)+6))
      (QueueColor.trial code labels m p (false::l) (one (q+1) (false::r)))
      (point (p+(m+2)-1) (q+1) l r) := by
  obtain ⟨a,⟨dvd,le,mx⟩,h⟩ :=
    QueueColor.bounded (rules true e) m p (p+(m+2)) (by omega) (false::l) (one (q+1) (false::r))
  have pos : 0<a := by
    by_contra! z
    exact mx 2 (by omega) (by omega) even
  rw [identifies dvd le mx]
  exact h.plus (turn true e (p+(m+2)) a (by omega) pos (by omega) l (one q (false::r)))

theorem exactLift (e : Hole) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (big : 3≤q) (even : 2∣p+q) (l r : Bits) :
    Go (sensor e) (cost p q (selected (p+q) (q-2)))
      (point p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  have g := (twoPrimes true e hp hq l r).plus (join e p hq.two_le l r)
  have h := boundedTurn e p (q-2) (by omega) (by rwa [show q-2+2=q by omega]) 2 l r
  rw [show q-2+2=q by omega] at h
  exact (g.plus h).time (by unfold cost;omega)

def jumpCost (p q : ℕ) :=
  2*q+13+(trialCost q p+(turnCost (p+(q+2)) (selected (p+(q+2)) q)+6))

theorem reload (p q : ℕ) (l r : Bits) :
    Go (sensor start) (2*q+13) (signal p q l (zero 4 r))
      (QueueColor.trial code labels q p (false::l) (one 4 (false::r))) := by
  let x := false::back p l
  let y := false::one 4 (false::r)
  let z := false::one (p+2) (false::false::l)
  have g : Go (sensor start) 8 (signal p q l (zero 4 r)) (L 15 (one (q+1) x) y) := rfl
  have scan := Go.sweepL (show act (sensor start) 15 true=some (true,false,15) from rfl)
    (q+1) x y
  have post : Go (sensor start) 4 (L 15 x (one (q+1) y)) (R 1 z (one q y)) := rfl
  have clear := Go.sweepR (show act (sensor start) 1 true=some (false,true,1) from rfl)
    q z y
  have move := ((g.plus scan).plus post).plus clear
  change Go (sensor start) _ _ (R 1 (zero (q+1) (one (p+2) (false::false::l))) y)
  have push : zero q z=zero (q+1) (one (p+2) (false::false::l)) := by exact rep_push false q _
  rw [←push]
  exact move.time (by omega)

theorem jump {p q : ℕ} (hq : 1≤q) (even : 2∣p+q) (l r : Bits) :
    Go (sensor start) (jumpCost p q) (signal p q l (zero 4 r)) (point (p+q+1) 4 l r) := by
  have h := boundedTurn start p q hq (by omega) 3 l r
  rw [show p+(q+2)-1=p+q+1 by omega] at h
  exact (reload p q l r).plus h

theorem wrongRow {p q : ℕ} (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (even : 2∣p+q)
    (l r : Bits) :
    Go (sensor start) (signalCost p q+jumpCost p q) (point p q l (zero 5 r))
      (point (p+q+1) 4 l r) :=
  (report start hp hq bad l (zero 4 r)).plus (jump (by omega) even l r)

end TM17.Turn.Branch.Sensor
#print axioms TM17.Turn.Branch.Sensor.exactLift
#print axioms TM17.Turn.Branch.Sensor.reload
#print axioms TM17.Turn.Branch.Sensor.jump
#print axioms TM17.Turn.Branch.Sensor.wrongRow
