import Marker19
set_option autoImplicit false
namespace TM19.Marker
open ZeroStart Online S

theorem small (n : ℕ) (b : BadEven n) (size : n ≤ 36) : False := by
  obtain ⟨lo,⟨k,eq⟩,bad⟩ := b
  have range : 2≤k ∧ k≤18 := by omega
  obtain ⟨ka,kb⟩ := range
  subst n
  interval_cases k
  · exact bad 2 2 (by decide) (by decide) rfl
  · exact bad 3 3 (by decide) (by decide) rfl
  · exact bad 3 5 (by decide) (by decide) rfl
  · exact bad 3 7 (by decide) (by decide) rfl
  · exact bad 5 7 (by decide) (by decide) rfl
  · exact bad 3 11 (by decide) (by decide) rfl
  · exact bad 3 13 (by decide) (by decide) rfl
  · exact bad 5 13 (by decide) (by decide) rfl
  · exact bad 3 17 (by decide) (by decide) rfl
  · exact bad 3 19 (by decide) (by decide) rfl
  · exact bad 5 19 (by decide) (by decide) rfl
  · exact bad 3 23 (by decide) (by decide) rfl
  · exact bad 5 23 (by decide) (by decide) rfl
  · exact bad 7 23 (by decide) (by decide) rfl
  · exact bad 3 29 (by decide) (by decide) rfl
  · exact bad 3 31 (by decide) (by decide) rfl
  · exact bad 5 31 (by decide) (by decide) rfl

theorem blocked (a : Action) (s : S) (h : s=D ∨ s=O) :
    ¬ (∀ t, Stops (tick (probe a)) (seed s) t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  intro cert
  rcases h with rfl | rfl
  · obtain ⟨n,b,e⟩ := cert 16 (failsD a)
    exact small n b e
  · obtain ⟨n,b,e⟩ := cert 15 (failsO a)
    exact small n b (by omega)
end TM19.Marker
#print axioms TM19.Marker.blocked
