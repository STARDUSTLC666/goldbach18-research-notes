import Prefix203Orbit
import Prefix203Bounds
import Task16

/-! Normalization to state zero and comparison with the official problem
and the accepted 17-state table. No claim about exhaustiveness of the list
is made in this file. -/
set_option autoImplicit false
set_option maxHeartbeats 65000000
set_option maxRecDepth 20000
namespace TM17.Prefix203

open Bound16

def swapG (s : Fin 16) : Fin 16 := if s = 0 then 6 else if s = 6 then 0 else s
theorem swapTwice : ∀ s, swapG (swapG s) = s := by decide +kernel

def changeState (x : Config 16) : Config 16 := (swapG x.1,x.2)
def changeMove (a : Move 16) : Move 16 := (a.1,a.2.1,swapG a.2.2)

def normalized (i : Fin 24) : Machine 16 := fun s =>
  let row := machine i (swapG s)
  (row.1.map changeMove, row.2.map changeMove)

theorem convertedAct (i : Fin 24) (s : Fin 16) (b : Bool) :
    act (normalized i) (swapG s) b = (act (machine i) s b).map changeMove := by
  cases b <;> simp [act,normalized,swapTwice]

theorem changed (i : Fin 24) (x : Config 16) :
    step (normalized i) (changeState x) = (step (machine i) x).map changeState := by
  change (act (normalized i) (swapG x.1) (x.2 0)).map _ =
    ((act (machine i) x.1 (x.2 0)).map _).map _
  rw [convertedAct]
  cases act (machine i) x.1 (x.2 0) <;> rfl

theorem simulation (i : Fin 24) (t : ℕ) :
    run (normalized i) (blank 0) t = (run (machine i) (blank 6) t).map changeState := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run _ _ t).bind _ = ((run _ _ t).bind _).map _
    rw [ih]
    cases run (machine i) (blank 6) t with
    | none => rfl
    | some x => exact changed i x

theorem terminates (i : Fin 24) (t : ℕ) :
    haltAt (normalized i) (blank 0) t ↔ stopTime i = some t := by
  rw [← exactStop]
  unfold haltAt HaltAt
  rw [simulation]
  cases run (machine i) (blank 6) t with
  | none => simp
  | some x => simp [changed]

theorem nonrepeating {i : Fin 24} (h : stopTime i = none) {t u : ℕ} (lt : t < u) :
    run (normalized i) (blank 0) t ≠ run (normalized i) (blank 0) u := by
  have cancel (a : Option (Config 16)) : (a.map changeState).map changeState = a := by
    cases a with
    | none => rfl
    | some x => simp [changeState,swapTwice]
  rw [simulation,simulation]
  intro eq
  exact neverRepeats h lt ((cancel _).symm.trans
    ((congrArg (Option.map changeState) eq).trans (cancel _)))

theorem timing (i : Fin 24) : Timing (normalized i) 0 ↔ stopTime i = none := by
  rw [← sound_iff]
  unfold Timing sound
  simp only [terminates,exactStop]
  rfl

theorem correctExactly (i : Fin 24) :
    Correct (normalized i) 0 ↔ stopTime i = none ∧ ¬ ∃ n, Bad n := by
  rw [Correct,timing]
  simp only [terminates]
  constructor
  · rintro ⟨h,r⟩
    refine ⟨r,fun e => ?_⟩
    obtain ⟨t,ht⟩ := h.mpr e
    rw [r] at ht
    contradiction
  · rintro ⟨r,h⟩
    refine ⟨iff_of_false ?_ h,r⟩
    rintro ⟨t,ht⟩
    rw [r] at ht
    contradiction

theorem hole : ∀ i : Fin 24, Missing (normalized i) := by
  unfold Missing
  decide +kernel

theorem initialCheck : ∀ i : Fin 24,
    segment (normalized i) 203 0 (vacant 0) = true ∧
    (stopTime i = some 204 → segment (normalized i) 204 0 (vacant 0) = true) := by
  decide +kernel

theorem first203 (i : Fin 24) : Agrees (normalized i) 203 := by
  intro j l
  exact (fromSegment (initialCheck i).1 j l).trans (refMoves j (by omega)).symm

theorem first204 (i : Fin 24) : Agrees (normalized i) 204 ↔ stopTime i = some 204 := by
  constructor
  · intro h
    exact (terminates i 204).mp (stop204 (agreesIff.mp h) (hole i))
  · intro h
    exact agreesIff.mpr (fromSegment ((initialCheck i).2 h))

end TM17.Prefix203
#print axioms TM17.Prefix203.first203
#print axioms TM17.Prefix203.first204
#print axioms TM17.Prefix203.correctExactly
#print axioms TM17.Prefix203.nonrepeating
