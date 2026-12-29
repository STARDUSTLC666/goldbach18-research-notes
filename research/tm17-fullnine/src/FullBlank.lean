import FullNine
/-! The same table from an actual all-zero tape starts at (2,2),
advances to (4,2), then mishandles the first left composite.  Its entire
subsequent orbit eventually drifts left. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace TM17.Nine
open Cap (entry gate payload)

def seed := R (k:=17) 14 (zero 10 []) (zero 14 [])
def pairFour := entry 2 1 (zero 9 []) (payload 0 0 (zero 7 []))
def pairSix := entry 4 2 (zero 9 []) (payload 0 0 (zero 5 []))
def hitFour := gate 4 1 (zero 9 []) (payload 0 0 (zero 5 []))
def stray := entry 7 6 (zero 8 []) (zero 6 [])
def trail := false::one 6 (false::false::true::zero 6 [])

theorem start : view seed=blank 14 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero 10 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 13 allZero_nil j

theorem boot : Go machine 7 seed pairFour := rfl

theorem advance : Go machine 22 pairFour pairSix :=
  Cap.doublePrime control Nat.prime_two Nat.prime_two (by decide : 1≤1)
    (by decide) (show 2=0+0+2 from rfl) (zero 9 []) (zero 6 [])

theorem leftFour : Go machine 19 pairSix hitFour := rfl
theorem overrun : Go machine 21 hitFour stray := rfl

theorem drift : Go machine 387 seed (L 6 (zero 8 []) trail) := by
  have h : Go machine 306 stray (gate 7 0 (zero 8 []) (zero 6 [])) :=
    Cap.passPrime (Cap.ctl control) (by decide : Nat.Prime 7)
      (by decide : 1≤6) (by decide) _ _
  have last : Go machine 12 (gate 7 0 (zero 8 []) (zero 6 []))
      (L 6 (zero 8 []) trail) := rfl
  exact ((((boot.plus advance).plus leftFour).plus overrun).plus h).plus last

def moving (t : ℕ) : Tape 17 := L 6 (zero (8-t) []) (one t trail)

theorem sweep (t : ℕ) : Go machine t (moving 0) (moving t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply ih.plus
    unfold moving
    rw [show 8-(t+1)=8-t-1 by omega]
    generalize 8-t = k
    match k with
    | 0 | 1 | _+2 => rfl

theorem fromBlank :
    run machine (blank 14) 7=some (view pairFour) ∧
    run machine (blank 14) 29=some (view pairSix) ∧
    run machine (blank 14) 48=some (view hitFour) ∧
    run machine (blank 14) 69=some (view stray) ∧
    ∀ t, run machine (blank 14) (387+t)=some (view (moving t)) := by
  rw [←start]
  have x := boot.plus advance
  have y := x.plus leftFour
  exact ⟨iterate_sound boot,iterate_sound x,iterate_sound y,
    iterate_sound (y.plus overrun),fun t => iterate_sound (drift.plus (sweep t))⟩

theorem never (t : ℕ) : run machine (blank 14) t≠none := by
  intro h
  have z := fromBlank.2.2.2.2 t
  rw [Nat.add_comm,run_add,h] at z
  contradiction

end TM17.Nine
#print axioms TM17.Nine.boot
#print axioms TM17.Nine.advance
#print axioms TM17.Nine.fromBlank
#print axioms TM17.Nine.never
