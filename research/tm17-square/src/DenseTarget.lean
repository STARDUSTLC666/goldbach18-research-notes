import DenseSquare
/-! Public goal copied from the local R80 BeaconTarget.lean.
The theorem proved below replaces only the all-zero initial tape.
https://www.goldbach.tech/api/task?lemma=L-goldbach-tm-goldbach17-blank-search -/
set_option autoImplicit false
namespace TM17.Dense.Queue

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

def WithTape (cells : ℤ → Bool) : Prop := by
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

def Bad (n : ℕ) : Prop :=
  4≤n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p+q≠n

theorem badIff (n : ℕ) : Bad n ↔ 4≤n ∧ n%2=0 ∧ ¬Has n := by
  constructor
  · rintro ⟨lo,⟨k,e⟩,no⟩
    refine ⟨lo,by omega,?_⟩
    rintro ⟨a,b,ha,hb,s⟩
    exact no a b ha hb s
  · rintro ⟨lo,even,no⟩
    exact ⟨lo,⟨n/2,by omega⟩,fun a b ha hb s => no ⟨a,b,ha,hb,s⟩⟩

theorem spec :
    ((∃ t, EndAt sparse tape t) ↔ ∃ n, Bad n) ∧
    (∀ t, EndAt sparse tape t → ∃ n, Bad n ∧ n≤2*t+4) := by
  refine ⟨reduction.1.trans (exists_congr fun n => (badIff n).symm),?_⟩
  intro t h
  obtain ⟨n,lo,even,no,bd⟩ := reduction.2 t h
  exact ⟨n,(badIff n).mpr ⟨lo,even,no⟩,by omega⟩

theorem supplied : WithTape tape.2 := ⟨sparse,spec⟩

theorem publicShape : PublicGoal ↔ WithTape (fun _ => false) := Iff.rfl

theorem blankStep : step sparse (blank 0)=some (blank 0) := by
  change some ((0:Fin 17),fun i : ℤ => if i+1=0 then false else false)=_
  simp [blank]

theorem blankRun (t : ℕ) : run sparse (blank 0) t=some (blank 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,ih]
    exact blankStep

theorem genuineBlank :
    (((∃ t, EndAt sparse (blank 0) t) ↔ ∃ n, Bad n) ∧
      (∀ t, EndAt sparse (blank 0) t → ∃ n, Bad n ∧ n≤2*t+4)) ↔
      (∀ n, 4≤n → n%2=0 → Has n) := by
  have alive (t : ℕ) : ¬EndAt sparse (blank 0) t := by
    intro h
    have dead := (endIff.mp h).2
    rw [blankRun] at dead
    contradiction
  constructor
  · intro f n lo even
    by_contra h
    obtain ⟨t,g⟩ := f.1.mpr ⟨n,(badIff n).mpr ⟨lo,even,h⟩⟩
    exact alive t g
  · intro all
    refine ⟨iff_of_false (fun ⟨t,h⟩ => alive t h) ?_,fun t h => (alive t h).elim⟩
    rintro ⟨n,bad⟩
    obtain ⟨lo,even,no⟩ := (badIff n).mp bad
    exact no (all n lo even)

end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.supplied
#print axioms TM17.Dense.Queue.publicShape
#print axioms TM17.Dense.Queue.genuineBlank
