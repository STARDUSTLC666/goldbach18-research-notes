import SwitchBlank
/-! Consequence for the conjunction of the blank search equivalence
and the quantitative witness requirement. -/
set_option autoImplicit false
namespace TM104.Switch
open ZeroStart

def blankStops (m : Mode) (q : Fin m.size) (t : ℕ) :=
    Stops (step m) (q,fun _ => false) t

theorem boundIff (m : Mode) (q : Fin m.size) :
    (∀ t, blankStops m q t → ∃ n, BadEven n ∧ n ≤ 2*t+4) ↔
      ¬ ∃ t, blankStops m q t := by
  constructor
  · rintro sound ⟨t,h⟩
    obtain ⟨n,⟨lo,⟨k,e⟩,bad⟩,hi⟩ := sound t h
    have := anyStart m q t h
    rcases (show n=4 ∨ n=6 by omega) with f|f
    · exact bad 2 2 (by decide) (by decide) f.symm
    · exact bad 3 3 (by decide) (by decide) f.symm
  · exact fun never t h => (never ⟨t,h⟩).elim

theorem targetIff (m : Mode) (q : Fin m.size) :
    (((∃ t, blankStops m q t) ↔ ∃ n, BadEven n) ∧
      (∀ t, blankStops m q t → ∃ n, BadEven n ∧ n ≤ 2*t+4)) ↔
      (¬ ∃ t, blankStops m q t) ∧ (¬ ∃ n, BadEven n) := by
  rw [boundIff]
  tauto

theorem initialIff (m : Mode) :
    (((∃ t, blankStops m 0 t) ↔ ∃ n, BadEven n) ∧
      (∀ t, blankStops m 0 t → ∃ n, BadEven n ∧ n ≤ 2*t+4)) ↔
      ¬ ∃ n, BadEven n := by
  rw [targetIff]
  have k : ¬ ∃ t, blankStops m 0 t := by
    rintro ⟨t,g⟩
    exact blankNever m t g
  exact and_iff_right k

end TM104.Switch
#print axioms TM104.Switch.targetIff
#print axioms TM104.Switch.initialIff
