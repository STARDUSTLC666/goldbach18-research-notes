import RelayTwo
/-! Main statement for the two-mark start. Configurations compare
the state and the entire tape relative to the head. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Relay

theorem enabled (x : Config 17) : ∃ y, step table x=some y := by
  have e := total x.1 (x.2 0)
  obtain ⟨w,h⟩ := Option.isSome_iff_exists.mp e
  simp only [step]
  unfold act at h
  rw [h]
  exact ⟨_,rfl⟩

theorem live (x : Config 17) (t : ℕ) : ∃ y, run table x t=some y ∧ step table y≠none := by
  have always (z : Config 17) : step table z≠none := by
    obtain ⟨_,e⟩ := enabled z
    rw [e];exact Option.some_ne_none _
  induction t with
  | zero => exact ⟨x,rfl,always x⟩
  | succ t ih =>
    obtain ⟨y,g,_⟩ := ih
    obtain ⟨w,h⟩ := enabled y
    exact ⟨w,by rw [run_add,g];exact h,always _⟩

/-- All four assertions concern one fixed table and one fixed input.
The first assertion rules out interpreting a repeated configuration as a halt. -/
theorem twoMarkResult :
    let x : Config 17 := (0, fun i : ℤ => decide (i=9 ∨ i=10))
    let trajectory := run table x
    let failure := fun n : ℕ => 4≤n ∧ 2∣n ∧
      ¬∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n
    (∀ t, ∃ y, trajectory t=some y ∧ step table y≠none) ∧
    (Function.Injective trajectory ↔
      ∀ n : ℕ, 4≤n → 2∣n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ∧
    ((∃ t, ∃ i<t, ∃ y, trajectory i=some y ∧ trajectory t=some y) ↔
      ∃ n, failure n) ∧
    (∀ i t, i<t → trajectory i=trajectory t → ∃ n, failure n ∧ n<t) :=
  ⟨live seed, Two.equivalence.2.2, Two.equivalence.1, fun _ _ h e => Two.bound h e⟩

end TM17.Relay
#print axioms TM17.Relay.live
#print axioms TM17.Relay.twoMarkResult
