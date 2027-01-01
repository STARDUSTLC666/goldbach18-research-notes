import Gate17
/-! Exact timing and minimality of the reported counterexample,
followed by a direct witness to the published 17-state proposition. -/
set_option autoImplicit false
namespace QuickStream.Gate17
open ZeroStart Classical

theorem stops (t : Nat) :
    Stops (update program) initial t ↔ quiet t ∧ alarm (trace t) := by
  unfold Stops
  change (∃ c, reaches t = some c ∧ _) ↔ _
  rw [follows]
  by_cases h : quiet t
  · simp [h,project]
  · simp [h]

theorem leastAt {t : Nat} (h : Stops (update program) initial t) :
    ∃ n, IsLeast {n | BadEven n} n ∧ reaches t=some (lift (output n)) ∧
      (n+1)^2+301 ≤ 2*t ∧ n≤2*t+4 := by
  obtain ⟨early,a⟩ := (stops t).mp h
  obtain ⟨n,b,e,clock⟩ := decode a
  refine ⟨n,⟨b,?_⟩,?_,clock,(sound b.1 e).2.2⟩
  · intro m g
    change BadEven m at g
    obtain ⟨s,f⟩ := complete g
    by_contra! small
    have before := (order g.1 b.1 f e).mpr small
    exact early s before (by rw [f];exact outputAlarm m)
  · rw [follows,ite_eq_left early,e]

theorem certified : Certified program := by
  have bounded : ∀ t, Stops (update program) initial t → ∃ n, BadEven n ∧ n ≤ 2*t+4 := by
    intro t h
    obtain ⟨n,a,_,_,b⟩ := leastAt h
    exact ⟨n,a.1,b⟩
  refine ⟨⟨?_,?_⟩,bounded⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,b,_⟩ := bounded t h
    exact ⟨n,b⟩
  · intro bad
    have e := signals.mpr bad
    exact ⟨Nat.find e,(stops _).mpr ⟨fun j h => Nat.find_min e h,Nat.find_spec e⟩⟩

end QuickStream.Gate17
#print axioms QuickStream.Gate17.leastAt
#print axioms QuickStream.Gate17.certified

theorem QuickStream.Gate17.publicGoal : (by
  exact (
    let Config := Fin 17 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 17
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 17 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )) := by
  exact ⟨QuickStream.Gate17.program, QuickStream.Gate17.certified⟩
#print axioms QuickStream.Gate17.publicGoal
