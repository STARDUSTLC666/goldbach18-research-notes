import Parity19
/-! Finite state encoding adapted from R98 Numbered. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM19.Online
open ZeroStart S

def number : S → Fin 19
  | D => 0 | A => 1 | B => 2 | E => 3 | F => 4 | G => 5 | H => 6 | I => 7
  | J => 8 | K => 9 | L => 10 | M => 11 | N => 12 | O => 13 | P => 14 | Q => 15 | X => 16 | Y => 17 | Z => 18
def name : Fin 19 → S
  | 0 => D | 1 => A | 2 => B | 3 => E | 4 => F | 5 => G | 6 => H | 7 => I
  | 8 => J | 9 => K | 10 => L | 11 => M | 12 => N | 13 => O | 14 => P | 15 => Q | 16 => X | 17 => Y | _ => Z
theorem named (s : S) : name (number s)=s := by cases s <;> rfl
theorem numbered : ∀ j, number (name j)=j := by decide +kernel

abbrev Config := Fin 19 × (ℤ → Bool)
abbrev Row := Option (Instr (Fin 19)) × Option (Instr (Fin 19))
def encoded (i : Instr S) : Instr (Fin 19) := (i.1,i.2.1,number i.2.2)
def machine (q : Fin 19) : Row :=
  ((prog (name q) false).map encoded,(prog (name q) true).map encoded)

def next19 (x : Config) : Option Config :=
  let row := machine x.1
  (if x.2 0 then row.2 else row.1).map fun (bit,right,q) =>
    let d : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i+d
      if j=0 then bit else x.2 j)
def pack (x : Frame) : Config := (number x.1,x.2)
theorem packStep (x : Frame) : next19 (pack x) = (step x).map pack := by
  obtain ⟨s,t⟩ := x
  simp only [next19,pack,step,machine,named]
  cases h : t 0
  · cases prog s false <;> rfl
  · cases prog s true <;> rfl

def trace (t : ℕ) := iter step blank t
def run19 (t : ℕ) := iter next19 (0,fun _ => false) t
theorem rawRun (t : ℕ) : run19 t=(trace t).map pack := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run19 t).bind next19=((trace t).bind step).map pack
    rw [ih]
    cases trace t with
    | none => rfl
    | some x => exact packStep x

theorem rawHalts (t : ℕ) :
    Stops next19 (0,fun _ => false) t ↔ Stops step blank t := by
  unfold Stops
  change (∃ b, run19 t = some b ∧ next19 b = none) ↔
    (∃ b, trace t = some b ∧ step b = none)
  rw [rawRun]
  cases trace t with
  | none => simp
  | some d => simp [packStep]

theorem numberedGoal :
    ((∃ t, Stops next19 (0,fun _ => false) t) ↔ ∃ n, BadEven n) ∧
    (∀ t, Stops next19 (0,fun _ => false) t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  simp only [rawHalts]
  exact blankGoal
end TM19.Online
#print axioms TM19.Online.numberedGoal
