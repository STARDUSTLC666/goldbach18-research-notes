import LampTable
/-! The 16-state task as published on goldbach.tech. Blank input
and time are preserved by adding an unreachable seventeenth row. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Phase.Lamp

def Public16 : Prop := by
  exact (
    let Config := Fin 16 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 16
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 16 → Row,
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

def halt16 (m : Machine 16) (t : ℕ) :=
  ∃ z, run m (blank 0) t=some z ∧ step m z=none

def spec (m : Machine 16) : Prop :=
  ((∃ t, halt16 m t) ↔ ∃ n, officialBad n) ∧
  (∀ t, halt16 m t → ∃ n, officialBad n ∧ n≤2*t+4)

theorem target16 : Public16 ↔ ∃ m, spec m := Iff.rfl

def liftMove (a : Move 16) : Move 17 := (a.1,a.2.1,a.2.2.castSucc)
def liftConfig (z : Config 16) : Config 17 := (z.1.castSucc,z.2)
def addRow (m : Machine 16) (j : Fin 17) : Row 17 :=
  if h : j.val<16 then
    let r := m ⟨j.val,h⟩
    (r.1.map liftMove,r.2.map liftMove)
  else (none,none)

theorem inactive (m : Machine 16) : addRow m 16=(none,none) := by rfl


theorem commute (m : Machine 16) (z : Config 16) :
    step (addRow m) (liftConfig z) = (step m z).map liftConfig := by
  unfold step addRow liftConfig
  simp only [Fin.val_castSucc,dite_eq_left z.1.isLt]
  cases z.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (m z.1).1 <;> rfl
  · simp only [ite_true]
    cases (m z.1).2 <;> rfl

theorem timeExact (m : Machine 16) (t : ℕ) :
    run (addRow m) (blank 0) t=(run m (blank 0) t).map liftConfig := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add m,ih]
    cases run m (blank 0) t with
    | none => rfl
    | some z => exact commute m z

theorem haltExact (m : Machine 16) (t : ℕ) :
    halted (addRow m) 0 t ↔ halt16 m t := by
  unfold halted halt16
  rw [timeExact]
  constructor
  · rintro ⟨z,g,d⟩
    obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp g
    rw [commute] at d
    exact ⟨x,h,Option.map_eq_none_iff.mp d⟩
  rintro ⟨z,g,d⟩
  exact ⟨liftConfig z,by rw [g];rfl,by rw [commute,d];rfl⟩

theorem padGoal : Public16 → PublicGoal := by
  intro a
  obtain ⟨m,h⟩ := target16.mp a
  refine ⟨addRow m,?_⟩
  change ((∃ t, halted (addRow m) 0 t) ↔ ∃ n, officialBad n) ∧
    (∀ t, halted (addRow m) 0 t → ∃ n, officialBad n ∧ n≤2*t+4)
  simp only [haltExact]
  exact h

theorem noHalt (t : ℕ) : ¬halt16 machine t := by
  rintro ⟨z,g,h⟩
  apply defined (t+1)
  change (run machine (blank 0) t).bind _=none
  rw [g,Option.bind_some,h]

/-- Logical cost of using this particular machine as a witness. -/
theorem remaining : spec machine ↔ ∀ n, ¬officialBad n := by
  constructor
  · intro h n b
    obtain ⟨t,g⟩ := h.1.mpr ⟨n,b⟩
    exact noHalt t g
  intro h
  constructor
  · exact ⟨fun ⟨t,g⟩ => (noHalt t g).elim,fun ⟨n,b⟩ => (h n b).elim⟩
  exact fun t g => (noHalt t g).elim

end TM17.Phase.Lamp
#print axioms TM17.Phase.Lamp.haltExact
#print axioms TM17.Phase.Lamp.padGoal
#print axioms TM17.Phase.Lamp.remaining
