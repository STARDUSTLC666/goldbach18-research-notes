import BeaconZero
/-! Exact public statement from the local 2026-12-28 task API snapshot
for L-goldbach-tm-goldbach17-blank-search.
https://www.goldbach.tech/api/task?lemma=L-goldbach-tm-goldbach17-blank-search
The public blank goal is included for comparison only. The two-input target adapted here from RelayTarget
uses two explicit periodic inputs and one shared transition table. -/
set_option autoImplicit false
namespace TM17.Beacon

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

def WithTwoTapes (left right : ℤ → Bool) : Prop := by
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
      let initial := fun (cells : ℤ → Bool) => ((0, cells) : Config)
      let run := fun (cells : ℤ → Bool) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some (initial cells))
          (fun _ previous => previous.bind step) t
      let haltAt := fun (cells : ℤ → Bool) (t : ℕ) =>
        ∃ c : Config, run cells t = some c ∧ step c = none
      let hit := fun t => haltAt left t ∨ haltAt right t
      ((∃ t : ℕ, hit t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, hit t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )

/-- This is a two-input statement, with ordinary 17-state semantics and
the very same existentially quantified transition table for both tapes. -/
theorem suppliedTarget : WithTwoTapes (stream 6).2 (stream 8).2 :=
  ⟨machine0,machine0Spec⟩

/-- If both initial tapes coincide the disjunction is redundant.
With two blank tapes this recovers the public question. -/
theorem publicShape : PublicGoal ↔ WithTwoTapes (fun _ => false) (fun _ => false) := by
  unfold PublicGoal WithTwoTapes
  simp only [or_self]

/-- On a genuinely blank tape, using this particular normalized table
would require a separate proof of the full Goldbach assertion. -/
theorem sameTableBlank :
    (((∃ t, HaltAt0 (blank 0) t) ↔ (∃ n, Bad n)) ∧
      (∀ t, HaltAt0 (blank 0) t → ∃ n, Bad n ∧ n≤2*t+4)) ↔
      (∀ n : ℕ, 4≤n → Even n → Has n) := by
  have impossible (t : ℕ) : ¬HaltAt0 (blank 0) t := by
    rintro ⟨y,path,stop⟩
    rw [blank0] at path
    obtain rfl := Option.some.inj path
    contradiction
  constructor
  · intro spec n low even
    by_contra h
    have bad : Bad n := ⟨low,even,fun p q hp hq e => h ⟨p,q,hp,hq,e⟩⟩
    obtain ⟨t,hit⟩ := spec.1.mpr ⟨n,bad⟩
    exact impossible t hit
  · intro good
    refine ⟨⟨?_,?_⟩,fun t hit => (impossible t hit).elim⟩
    · rintro ⟨t,hit⟩
      exact (impossible t hit).elim
    · rintro ⟨n,low,ev,bad⟩
      obtain ⟨p,q,hp,hq,e⟩ := good n low ev
      exact (bad p q hp hq e).elim

end TM17.Beacon
#print axioms TM17.Beacon.suppliedTarget
#print axioms TM17.Beacon.publicShape
#print axioms TM17.Beacon.sameTableBlank
