import TmGoldbach17BlankSearch
/-! Check the accepted proof against the original public proposition. -/
set_option autoImplicit false
namespace TM17.Acceptance

def original : Prop := by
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
  )

theorem checked : original := Conjectures.Goldbach.TmGoldbach17BlankSearch

theorem concrete : ZeroStart.Certified ZeroStart.Glory.machine := ZeroStart.Glory.certified

theorem haltSlot : ∀ i : Fin 17, ∀ b : Bool,
    (if b then (ZeroStart.Glory.machine i).2 else (ZeroStart.Glory.machine i).1) = none ↔
       i=14 ∧ b=false := by decide +kernel

end TM17.Acceptance
#print axioms Conjectures.Goldbach.TmGoldbach17BlankSearch
#print axioms TM17.Acceptance.checked
#print axioms TM17.Acceptance.concrete
#print axioms TM17.Acceptance.haltSlot
