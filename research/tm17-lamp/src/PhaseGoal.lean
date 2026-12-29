import PhaseLadder
/-! Public task L-goldbach-tm-goldbach17-blank-search.
The final theorem is conditional. It provides a relabeling, not
a completed transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Phase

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

def officialBad (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n

theorem translate (n : ℕ) : Bad n ↔ officialBad n := by
  constructor
  · rintro ⟨lo,ev,neg⟩
    exact ⟨lo,even_iff_two_dvd.mpr ev,fun p q a b h => neg ⟨p,q,a,b,h⟩⟩
  rintro ⟨lo,ev,neg⟩
  exact ⟨lo,even_iff_two_dvd.mp ev,fun ⟨p,q,a,b,h⟩ => neg p q a b h⟩

def flip (s i : Fin 17) := if i=0 then s else if i=s then 0 else i
theorem inverse : ∀ s i, flip s (flip s i)=i := by decide +kernel
theorem beginZero : ∀ s, flip s s=0 := by decide +kernel

section Relabel
variable (m : Machine 17) (s : Fin 17)

def nextLabel (a : Move 17) : Move 17 := (a.1,a.2.1,flip s a.2.2)
def relabel (x : Config 17) : Config 17 := (flip s x.1,x.2)
def zeroStart : Machine 17 := fun i =>
  ((m (flip s i)).1.map (nextLabel s),(m (flip s i)).2.map (nextLabel s))

theorem changeStep (x : Config 17) :
    step (zeroStart m s) (relabel s x)=(step m x).map (relabel s) := by
  unfold step zeroStart relabel
  simp only [inverse]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (m x.1).1 <;> rfl
  · simp only [ite_true]
    cases (m x.1).2 <;> rfl

theorem changeRun (x : Config 17) (t : ℕ) :
    run (zeroStart m s) (relabel s x) t=(run m x t).map (relabel s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add m,ih]
    cases run m x t with
    | none => rfl
    | some z => exact changeStep m s z

def halted (t : ℕ) : Prop := ∃ z, run m (blank s) t=some z ∧ step m z=none

theorem haltIff (t : ℕ) : halted (zeroStart m s) 0 t ↔ halted m s t := by
  have b : blank (0:Fin 17) = relabel s (blank s) := by simp [relabel,blank,beginZero]
  unfold halted
  rw [b,changeRun]
  constructor
  · rintro ⟨z,h,d⟩
    obtain ⟨y,g,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [changeStep] at d
    exact ⟨_,g,Option.map_eq_none_iff.mp d⟩
  rintro ⟨z,h,d⟩
  exact ⟨relabel s z,by rw [h];rfl,by rw [changeStep,d];rfl⟩
end Relabel

/-- Also usable with different transition tables and layouts. -/
theorem criterion {m : Machine 17} {s : Fin 17}
    (eq : (∃ t, halted m s t) ↔ ∃ n, Bad n)
    (time : ∀ t, halted m s t → ∃ n, Bad n ∧ n ≤ 2*t+4) : PublicGoal := by
  refine ⟨zeroStart m s,?_⟩
  change ((∃ t, halted (zeroStart m s) 0 t) ↔ ∃ n, officialBad n) ∧
    (∀ t, halted (zeroStart m s) 0 t → ∃ n, officialBad n ∧ n≤2*t+4)
  simp only [haltIff,←translate]
  exact ⟨eq,time⟩

theorem conditional {f : Free} {s : Fin 17} {k : ℕ}
    (left : LeftReturn f) (right : RightReturn f)
    (boot : run (table f) (blank s) k=some seed) : PublicGoal := by
  obtain ⟨eq,time⟩ := transfer left right s k boot
  exact criterion (m:=table f) (s:=s) eq time

end TM17.Phase
#print axioms TM17.Phase.haltIff
#print axioms TM17.Phase.conditional
