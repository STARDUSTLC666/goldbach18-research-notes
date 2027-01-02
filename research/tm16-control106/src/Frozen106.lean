import Site106
import Distance106
/-! Goldbach task L-goldbach-tm-goldbach16-blank-search.
Inside the existential the one added line is the extra Control
restriction. It is essential, and is not in the official task.
The proof below uses definitional equality, without rewriting. -/
set_option autoImplicit false
namespace R106.Flow

def restrictedText : Prop :=
    let Config := Fin 16 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 16
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 16 → Row,
      Nonempty (Control (readRows M)) ∧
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

theorem interfaceCheck : restrictedText ↔ ∀ n, ¬ZeroStart.BadEven n := restricted
end R106.Flow
#print axioms R106.Flow.interfaceCheck
#print axioms R106.Flow.sharpBound
#print axioms R106.Flow.restricted
#print axioms R106.Gap.sharp
#print axioms R106.classify
#print axioms R106.sharp
#print axioms R106.two
#print axioms Pair106.oneRow
