import FoldCycle
/-! Main result and a sufficient condition for a genuine halting replacement. -/
set_option autoImplicit false
namespace TM17.Fold
open Rows (Bad Has HaltAt BlankSpec)

theorem repeatIff : (∃ i j : ℕ, i<j ∧ trace i=trace j) ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨i,j,lt,g⟩
    obtain ⟨n,b⟩ := repeatForcesFailure lt g
    exact ⟨n,b.1⟩
  intro h
  obtain ⟨n,b⟩ := leastOfExists h
  obtain ⟨t,h⟩ := report b
  exact ⟨t,t+2,by omega,doubled h (signalPair _)⟩

theorem nonrepeatIff :
    (∀ i j : ℕ, i<j → trace i≠trace j) ↔ ∀ n : ℕ, 4≤n → n%2=0 → Has n := by
  constructor
  · intro inj n l e
    by_contra bad
    obtain ⟨i,j,lt,g⟩ := repeatIff.mpr ⟨n,(Rows.badIff n).mpr ⟨l,e,bad⟩⟩
    exact inj i j lt g
  intro good i j lt g
  obtain ⟨n,b⟩ := repeatIff.mp ⟨i,j,lt,g⟩
  obtain ⟨l,e,h⟩ := (Rows.badIff n).mp b
  exact h (good n l e)

def event (t : ℕ) := ∃ x, trace t=some x ∧ Signal x

theorem eventIff : (∃ t, event t) ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨t,x,h,a⟩
    exact repeatIff.mp ⟨t,t+2,by omega,doubled h a⟩
  intro h
  obtain ⟨n,b⟩ := leastOfExists h
  obtain ⟨t,h⟩ := report b
  exact ⟨t,_,h,signalPair _⟩

theorem correctCycle :
    (∀ t, ∃ x, run program (blank 0) t=some x) ∧
    ((∃ t, trace t=trace (t+2)) ↔ ∃ n, Bad n) ∧
    (∀ i j, i<j → trace i=trace j → ∃ n, Least n ∧ n≤i+1) := by
  refine ⟨alive,⟨?_,?_⟩,fun _ _ => timed⟩
  · rintro ⟨t,h⟩
    exact repeatIff.mp ⟨t,t+2,by omega,h⟩
  intro h
  obtain ⟨t,x,a,b⟩ := eventIff.mpr h
  exact ⟨t,doubled a b⟩

theorem exactScope : BlankSpec program 0 ↔ ¬∃ n, Bad n := by
  constructor
  · intro h g
    obtain ⟨t,a⟩ := h.1.mpr g
    exact neverHalt t a
  intro g
  exact ⟨iff_of_false (fun ⟨t,a⟩ => neverHalt t a) g,fun t a => (neverHalt t a).elim⟩

/-- Any replacement may change the trace. It must turn events into actual stops
and rule out stops without a sufficiently early event. -/
theorem replacement (M : Machine 17)
    (sound : ∀ t, HaltAt M (blank 0) t → ∃ i, event i ∧ i≤2*t+3)
    (complete : ∀ i, event i → ∃ t, HaltAt M (blank 0) t) :
    Rows.PublicGoal := by
  refine Rows.matchesGoal.mpr ⟨M,⟨?_,?_⟩,?_⟩
  · rintro ⟨t,a⟩
    obtain ⟨i,g,_⟩ := sound t a
    exact eventIff.mp ⟨i,g⟩
  · intro b
    obtain ⟨i,a⟩ := eventIff.mpr b
    exact complete i a
  intro t a
  obtain ⟨i,⟨x,h,g⟩,le⟩ := sound t a
  obtain ⟨n,l,b⟩ := timed (by omega) (doubled h g)
  exact ⟨n,l.1,by omega⟩

end TM17.Fold
#print axioms TM17.Fold.repeatIff
#print axioms TM17.Fold.nonrepeatIff
#print axioms TM17.Fold.eventIff
#print axioms TM17.Fold.correctCycle
#print axioms TM17.Fold.exactScope
#print axioms TM17.Fold.replacement

