import Fast20
/-! The binary machine, with Z assigned index 0. -/
set_option autoImplicit false
namespace TM20.Fast
open ZeroStart S

def number : S → Fin 20
  | Z => 0
  | A => 1
  | B => 2
  | D => 3
  | E => 4
  | F => 5
  | G => 6
  | H => 7
  | I => 8
  | J => 9
  | K => 10
  | L => 11
  | M => 12
  | N => 13
  | O => 14
  | P => 15
  | Q => 16
  | X => 17
  | Y => 18
  | W => 19
def name : Fin 20 → S
  | 0 => Z
  | 1 => A
  | 2 => B
  | 3 => D
  | 4 => E
  | 5 => F
  | 6 => G
  | 7 => H
  | 8 => I
  | 9 => J
  | 10 => K
  | 11 => L
  | 12 => M
  | 13 => N
  | 14 => O
  | 15 => P
  | 16 => Q
  | 17 => X
  | 18 => Y
  | _ => W

def trace (t : ℕ) := iter step blank t

theorem named (s : S) : name (number s)=s := by cases s <;> rfl
theorem numbered : ∀ j, number (name j)=j := by decide +kernel

abbrev Config := Fin 20 × (ℤ → Bool)
abbrev Row := Option (Instr (Fin 20)) × Option (Instr (Fin 20))
def encoded (i : Instr S) : Instr (Fin 20) := (i.1,i.2.1,number i.2.2)
def machine (q : Fin 20) : Row :=
  ((prog (name q) false).map encoded,(prog (name q) true).map encoded)

def next20 (x : Config) : Option Config :=
  let row := machine x.1
  (if x.2 0 then row.2 else row.1).map fun (bit,right,q) =>
    let d : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i+d
      if j=0 then bit else x.2 j)
def pack (x : Frame) : Config := (number x.1,x.2)
def unpack (x : Config) : Frame := (name x.1,x.2)
theorem packStep (x : Frame) : next20 (pack x) = (step x).map pack := by
  obtain ⟨s,t⟩ := x
  simp only [next20,pack,step,machine,named]
  cases h : t 0
  · cases prog s false <;> rfl
  · cases prog s true <;> rfl

def run20 (t : ℕ) := iter next20 (0,fun _ => false) t
theorem rawRun (t : ℕ) : run20 t=(trace t).map pack := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run20 t).bind next20=((trace t).bind step).map pack
    rw [ih]
    cases trace t with
    | none => rfl
    | some x => exact packStep x

theorem sameStop (t : ℕ) :
    Stops next20 (0,fun _ => false) t ↔ Stops step blank t := by
  change (∃ y,run20 t=some y ∧ next20 y=none) ↔ (∃ x,trace t=some x ∧ step x=none)
  rw [rawRun]
  cases trace t with
  | none => simp
  | some x => simp [packStep]

theorem numberedGoal :
    ((∃ t, Stops next20 (0,fun _ => false) t) ↔ ∃ n, BadEven n) ∧
    (∀ t, Stops next20 (0,fun _ => false) t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  simp only [sameStop]
  exact goal

end TM20.Fast
#print axioms TM20.Fast.numberedGoal
