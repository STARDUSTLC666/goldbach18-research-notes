import WeaveRow
/-! The actual all-zero run, including the row with total ten. -/
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 40000
namespace TM17.Weave.Blank
local notation "M" => table launchWord

def init : Tape 17 := ⟨3,[false],false,zero 25 []⟩

theorem start : view init = blank 3 := by
  have allZero (n j : ℕ) : (zero n [])[j]?.getD false = false := by
    induction n generalizing j with
    | zero => simp [zero,rep]
    | succ n ih => cases j with
      | zero => rfl
      | succ j => exact ih j
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | ofNat j => cases j with
    | zero => rfl
    | succ j => exact allZero 25 j
  | negSucc j => exact allZero 1 j

def ten (p q : ℕ) := pair p q [false] (zero 9 [])
def tenGate := gate 5 0 (back 5 [false]) (zero 10 [])
def tenSignal := signal 5 5 [false] (zero 7 [])

theorem first : Go M 960 init (ten 6 4) := by
  unfold Go
  decide +kernel

theorem moveTen (w : Wiring) : Go (table w) 103 (ten 6 4) (ten 5 5) := by
  have g := badLeft w (p:=6) (by decide) (by decide) 4 [false] (zero 9 [])
  exact g.time (by decide +kernel)

theorem gateTen (w : Wiring) : Go (table w) 274 (ten 5 5) tenGate := by
  have g := right w (p:=5) (q:=5) (by decide) (by decide) [false] (zero 10 [])
  rw [(test w (n:=5) (by decide) [] []).1.zero.mpr (by decide)] at g
  exact g.time (by decide +kernel)

theorem tenProgram (u : Option (Move 17)) :
    Go (table ⟨some (true,true,9),u⟩) 380 (ten 6 4) tenSignal := by
  have g := confirmed u (p:=5) (q:=5) (by decide) (by decide) [false] (zero 7 [])
  exact ((moveTen _).plus g).time (by decide +kernel)

theorem arrive : Go M 1337 init tenGate :=
  (first.plus (moveTen launchWord)).plus (gateTen launchWord)

theorem reach : Go M 1340 init tenSignal := first.plus (tenProgram (some (true,true,15)))

theorem boot : run M (blank 3) 960 = some (view (ten 6 4)) := by
  rw [←start]
  exact iterate_sound first

theorem accepted : run M (blank 3) 1340 = some (view tenSignal) := by
  rw [←start]
  exact iterate_sound reach

theorem early : run (table stopWord) (blank 3) 4 = none := rfl

theorem external :
    (run M (blank 3) 960).bind (fun c => run (table stopWord) c 380)=
      some (view tenSignal) ∧ step (table stopWord) (view tenSignal)=none := by
  rw [boot]
  exact ⟨iterate_sound (tenProgram none),rfl⟩

end TM17.Weave.Blank
#print axioms TM17.Weave.Blank.boot
#print axioms TM17.Weave.Blank.arrive
#print axioms TM17.Weave.Blank.accepted
#print axioms TM17.Weave.Blank.external
