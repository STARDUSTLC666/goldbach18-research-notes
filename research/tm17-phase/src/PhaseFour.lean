import PhaseUnit
import PhaseShift
import PhaseLadder
import PhaseBlank
import PhaseDeny
/-! Explicit completions that work on the first three lifts.
They never realize the prescribed fourth return. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
namespace TM17.Phase.Four
open Shift

def latency (d : Bool) := 3350+11*extra d
def residue := one 8 [false,false]
def initial := point 3 3 [false] (zero 11 [])

theorem trace : ∀ s d, Go (table (fill s d)) (latency d) initial (state 5 residue []) := by
  unfold Go
  decide +kernel

theorem initial_eq : view initial = seed := by
  have h := seed_pad 11
  rw [h]
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | ofNat j => cases j <;> rfl
  | negSucc j =>
    rcases j with _|_|_|_|_|_|j <;> first | rfl | exact allZero_cons allZero_nil j

theorem onset (s d : Bool) :
    run (table (fill s d)) seed (latency d) = some (epoch 5 residue) := by
  rw [←initial_eq]
  exact iterate_sound (trace s d)

theorem lives (s d : Bool) (t : ℕ) : run (table (fill s d)) seed t ≠ none :=
  escape (onset s d) t

theorem noRepeatSeed (s d : Bool) {a b : ℕ} (lt : a<b) :
    run (table (fill s d)) seed a ≠ run (table (fill s d)) seed b :=
  distinct (onset s d) lt

def exit9 := gate 9 2 [false] (one 4 [false])
theorem misses (s d : Bool) : ¬ Run (table (fill s d)) exit9 (point 8 4 [] []) := by
  have h : ∀ a b, deny (table (fill a b)) (point 8 4 [] []) 1930 exit9 exit9 0 1=true := by
    decide +kernel
  exact noPath (h s d)

theorem fails (s d : Bool) : ¬LeftReturn (fill s d) :=
  fun h => misses s d (h 9 3 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) [] [])

end TM17.Phase.Four
#print axioms TM17.Phase.Four.onset
#print axioms TM17.Phase.Four.lives
#print axioms TM17.Phase.Four.noRepeatSeed
#print axioms TM17.Phase.Four.fails
