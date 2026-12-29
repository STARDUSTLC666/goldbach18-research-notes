import WeaveBlank
/-! The fixed blank table next tests an odd sum and eventually
executes F0 forever. These are exact absolute clock times. -/
set_option autoImplicit false
set_option maxHeartbeats 35000000
set_option maxRecDepth 55000
namespace TM17.Weave.Blank
local notation "M" => table launchWord

def fifteen (p q : ℕ) := pair p q [false] (zero 4 [])
def oddSignal := signal 2 13 [false] (zero 2 [])
def ray (t : ℕ) := R (k:=17) 5
  (zero t (true::false::true::false::one 4 (false::one 14 [false,false,false]))) []

theorem skip : Go M 1672 tenSignal (fifteen 8 7) := by
  unfold Go
  decide +kernel

theorem startOdd : Go M 3012 init (fifteen 8 7) := reach.plus skip

theorem secondRow (w : Wiring) :
    Go (table w) 1830 (fifteen 8 7) (fifteen 2 13) := by
  have a := badLeft w (p:=8) (by decide) (by decide) 7 [false] (zero 4 [])
  have b := badRight w (p:=7) (q:=8) (by decide) (by decide) (by decide) [false] (zero 4 [])
  have c := badLeft w (p:=6) (by decide) (by decide) 9 [false] (zero 4 [])
  have d := badRight w (p:=5) (q:=10) (by decide) (by decide) (by decide) [false] (zero 4 [])
  have e := badLeft w (p:=4) (by decide) (by decide) 11 [false] (zero 4 [])
  have f := badRight w (p:=3) (q:=12) (by decide) (by decide) (by decide) [false] (zero 4 [])
  exact (((((a.plus b).plus c).plus d).plus e).plus f).time (by decide +kernel)

theorem oddProgram (u : Option (Move 17)) :
    Go (table ⟨some (true,true,9),u⟩) 3505 (fifteen 8 7) oddSignal := by
  have g := confirmed u (p:=2) (q:=13) (by decide) (by decide) [false] (zero 2 [])
  exact ((secondRow _).plus g).time (by decide +kernel)

theorem foundOdd : Go M 6517 init oddSignal :=
  startOdd.plus (oddProgram (some (true,true,15)))

theorem tail : Go M 3834 oddSignal (ray 0) := by
  unfold Go
  decide +kernel

theorem drift (t : ℕ) : Go M t (ray 0) (ray t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih.plus (show Go M 1 (ray t) (ray (t+1)) from rfl)

theorem fifteenAt : run M (blank 3) 3012=some (view (fifteen 8 7)) := by
  rw [←start]
  exact iterate_sound startOdd

theorem signalAt : run M (blank 3) 6517=some (view oddSignal) := by
  rw [←start]
  exact iterate_sound foundOdd

theorem escapes (t : ℕ) : run M (blank 3) (10351+t)=some (view (ray t)) := by
  rw [←start]
  exact iterate_sound ((foundOdd.plus tail).plus (drift t))

theorem last (t : ℕ) (h : 10351≤t) :
    ∃ c, run M (blank 3) t=some c ∧ c.1=5 ∧ c.2 0=false := by
  rw [←Nat.add_sub_of_le h]
  exact ⟨view (ray (t-10351)),escapes _,rfl,rfl⟩

end TM17.Weave.Blank
#print axioms TM17.Weave.Blank.fifteenAt
#print axioms TM17.Weave.Blank.secondRow
#print axioms TM17.Weave.Blank.signalAt
#print axioms TM17.Weave.Blank.escapes
