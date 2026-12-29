import Bound17
/-! This target is the public statement in the goldbach.tech task API
for L-goldbach-tm-goldbach17-blank-search, retrieved 2026-12-28.
https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search
It is used for a type comparison and a conditional reduction only. -/
set_option autoImplicit false
namespace TM17.Rows

def PublicGoal : Prop := by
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

theorem matchesGoal : PublicGoal ↔ ∃ M : Machine 17, BlankSpec M 0 := Iff.rfl

theorem submissionCriterion {M : Machine 17} {C W : ℕ → ℕ → Config 17}
    {base b : ℕ} {x : Config 17} (h : Scan M C W) (r : Reset M C W base)
    (lower : 4≤base) (even : base%2=0)
    (past : ∀ n, 4≤n → n<base → n%2=0 → Has n)
    (boot : run M (blank 0) b=some x)
    (budget : base≤2*b+4) (a : Row C base x) : PublicGoal :=
  matchesGoal.mpr ⟨M,timedCriterion h r lower even past boot budget a⟩

end TM17.Rows
#print axioms TM17.Rows.matchesGoal
#print axioms TM17.Rows.submissionCriterion
