import Readout
/-! Interpret the sixteen labels as Fin 16 with D numbered 0.
The event is checked on the same uninterrupted run. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM16.Bridge
open ZeroStart S

def number : S → Fin 16
  | D => 0 | A => 1 | B => 2 | E => 3 | F => 4 | G => 5 | H => 6 | I => 7
  | J => 8 | K => 9 | L => 10 | M => 11 | N => 12 | O => 13 | P => 14 | Q => 15
def name : Fin 16 → S
  | 0 => D | 1 => A | 2 => B | 3 => E | 4 => F | 5 => G | 6 => H | 7 => I
  | 8 => J | 9 => K | 10 => L | 11 => M | 12 => N | 13 => O | 14 => P | _ => Q
theorem named (s : S) : name (number s)=s := by cases s <;> rfl
theorem numbered : ∀ j, number (name j)=j := by decide +kernel

abbrev Config := Fin 16 × (ℤ → Bool)
abbrev Row := Option (Instr (Fin 16)) × Option (Instr (Fin 16))
def encoded (i : Instr S) : Instr (Fin 16) := (i.1,i.2.1,number i.2.2)
def machine (q : Fin 16) : Row :=
  ((prog (name q) false).map encoded,(prog (name q) true).map encoded)

def next16 (x : Config) : Option Config :=
  let row := machine x.1
  (if x.2 0 then row.2 else row.1).map fun (bit,right,q) =>
    let d : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i+d
      if j=0 then bit else x.2 j)
def pack (x : Frame) : Config := (number x.1,x.2)
def unpack (x : Config) : Frame := (name x.1,x.2)
theorem packStep (x : Frame) : next16 (pack x) = (step x).map pack := by
  obtain ⟨s,t⟩ := x
  simp only [next16,pack,step,machine,named]
  cases h : t 0
  · cases prog s false <;> rfl
  · cases prog s true <;> rfl

def run16 (t : ℕ) := iter next16 (0,fun _ => false) t
theorem rawRun (t : ℕ) : run16 t=(trace t).map pack := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run16 t).bind next16=((trace t).bind step).map pack
    rw [ih]
    cases trace t with
    | none => rfl
    | some x => exact packStep x

def Seen (t : ℕ) : Prop := ∃ y, run16 t=some y ∧ signal (unpack y)
theorem same (t : ℕ) : Seen t ↔ Event t := by
  unfold Seen Event
  rw [rawRun]
  cases trace t with
  | none => simp
  | some x => simp [pack,unpack,named]

theorem publicSignal :
    ((∃ t, Seen t) ↔ ∃ n, BadEven n) ∧
      (∀ t, Seen t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  simp only [same]
  exact signalGoal

theorem noHalt (t : ℕ) :
    ¬∃ y, run16 t=some y ∧ next16 y=none := by
  rintro ⟨y,h,k⟩
  rw [rawRun] at h
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [packStep,Option.map_eq_none_iff] at k
  exact live x k
end TM16.Bridge
#print axioms TM16.Bridge.publicSignal
#print axioms TM16.Bridge.noHalt
