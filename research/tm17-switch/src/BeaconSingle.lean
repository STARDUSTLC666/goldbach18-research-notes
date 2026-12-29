import BeaconCoverage
import BeaconTarget
/-! Exact one-tape analogue of the public target, changing only the cell initializer.
The given initializer is computable, infinite and nonblank. -/
set_option autoImplicit false
namespace TM17.Beacon.Plan

def WithOneTape (cells : ℤ → Bool) : Prop := by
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
      let initial : Config := (0, cells)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )

theorem blankShape : WithOneTape (fun _ => false) ↔ PublicGoal := Iff.rfl

theorem suppliedOne : WithOneTape (input marked).2 := ⟨machine0,singleSpec⟩

theorem nonblank : (input marked).2 0=true ∧ (start marked).1=0 := ⟨rfl,rfl⟩

theorem headerBits (f : ℕ → Bool) (z : ℤ) (hz : z≤6) :
    (input f).2 z=true ↔ z= -6 ∨ z= -5 ∨ z= -3 ∨ z=0 ∨ z=5 ∨ z=6 := by
  rw [agree f 0 z (by omega)]
  change (view (entry 6 [])).2 z=true ↔ _
  have h := cells (n:=6) (by decide) z
  rw [agrees 6 0 z (by omega)] at h
  change (view (entry 6 [])).2 z=true ↔ _ at h
  rw [h]
  omega

end TM17.Beacon.Plan
#print axioms TM17.Beacon.Plan.blankShape
#print axioms TM17.Beacon.Plan.suppliedOne
#print axioms TM17.Beacon.Plan.nonblank
#print axioms TM17.Beacon.Plan.headerBits
