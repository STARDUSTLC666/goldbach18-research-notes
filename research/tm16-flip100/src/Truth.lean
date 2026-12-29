import TrueRows
/-! Blank-search conditions. The extra two states are included in the count. -/
set_option autoImplicit false
namespace TM100.Flip
open ZeroStart S
theorem small {n : ℕ} (a : BadEven n) : 8 ≤ n := by
  obtain ⟨lo,⟨k,eq⟩,b⟩ := a
  by_contra! bad
  rcases (by omega : n=4 ∨ n=6) with rfl|rfl
  · exact b 2 2 (by decide) (by decide) rfl
  · exact b 3 3 (by decide) (by decide) rfl

theorem allRows :
    ((∃ t, Stops step blank t) ↔ ∃ k, BadEven (4+2*k)) ∧
    (∀ t, Stops step blank t → ∃ k, BadEven (4+2*k) ∧ k≤t) := by
  apply by_rows step blank (fun k => row (4+2*k)) (fun k => BadEven (4+2*k))
    2 246 (fun _ b => by have := small b; omega) (by decide) openRow
  intro k hk
  have even : Even (4+2*k) := ⟨k+2,by omega⟩
  rcases visit (4+2*k) (by omega) even with ⟨no,t,p⟩|⟨good,go⟩
  · exact Or.inl ⟨(rowIndex k).mpr no,t,_,p,halted _⟩
  · right
    refine ⟨fun b => (rowIndex k).mp b good,?_⟩
    rw [show 4+2*(k+1)=4+2*k+2 by omega]
    exact go.time_pos (distinct _ (by omega))

theorem blankGoal :
    ((∃ t, Stops step blank t) ↔ ∃ n, BadEven n) ∧
      (∀ t, Stops step blank t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  have ok (t : ℕ) (a : Stops step blank t) : ∃ n, BadEven n ∧ n ≤ 2*t+4 := by
    obtain ⟨k,b,le⟩ := allRows.2 t a
    exact ⟨_,b,by omega⟩
  refine ⟨⟨?_,?_⟩,ok⟩
  · rintro ⟨t,a⟩
    obtain ⟨n,b,_⟩ := ok t a
    exact ⟨n,b⟩
  · rintro ⟨n,b⟩
    have lo := small b
    obtain ⟨k,h⟩ := b.2.1
    have eq : 4+2*(k-2)=n := by omega
    exact allRows.1.mpr ⟨k-2,eq.symm ▸ b⟩
end TM100.Flip
#print axioms TM100.Flip.blankGoal
