import Splice
set_option autoImplicit false
namespace Splice100
open S Test

def sample (c0 c1 f1 o0 o1 : Act) : Table
 | (C,false) => c0
 | (C,true) => c1
 | (F,true) => f1
 | (B,false) => some (false,false,C)
 | (O,false) => o0
 | (O,true) => o1
 | k => (part false k).getD none

def small (c d x : Act) := sample c d x none (some (true,true,B))

theorem covered (u v w : Act) : Covers (small u v w) (part false) := by
  rintro ⟨s,b⟩ a h
  cases s <;> cases b <;> first | exact Option.some.inj h | contradiction

def stepN (m : Table) : Nat → Cfg → Option Cfg
  | 0, z => some z
  | n+1, z =>
    if out z then none else (move z (m (key z))).bind (stepN m n)

theorem witness {m : Table} {n : Nat} {i : Test} (ok : stepN m n (start i)=some (goal i)) :
    reaches m (goal i) (start i) n := by
  generalize start i = x at *
  induction n generalizing x with
  | zero => exact Option.some.inj ok
  | succ n ih =>
    cases h : out x
    · rw [stepN,h] at ok
      obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨h,z,a,ih z b⟩
    · simp [stepN,h] at ok

def originalTurn := small (some (true,false,F)) (some (true,false,G)) (some (true,false,C))
def reserveWrap := small (some (false,true,B)) (some (true,false,G)) (some (true,false,C))
def viaN := small (some (true,false,N)) (some (true,false,F)) (some (true,false,G))

/-- Drop just wrap. -/
theorem noWrapNeeded : ∀ i : Test, i≠wrap → ∃ n, reaches originalTurn (goal i) (start i) n := by
  intro i h
  cases i <;> first | contradiction | exact ⟨2,witness rfl⟩ | exact ⟨5,witness rfl⟩

/-- Drop just grow. -/
theorem noGrowNeeded : ∀ i : Test, i≠grow → ∃ n, reaches reserveWrap (goal i) (start i) n := by
  intro i h
  cases i <;> first | contradiction | exact ⟨2,witness rfl⟩ | exact ⟨5,witness rfl⟩

/-- Keep wrap and grow, but let C1 change as well. -/
theorem twoLive :
    Covers viaN (part false) ∧ reaches viaN (goal wrap) (start wrap) 1 ∧
    reaches viaN (goal grow) (start grow) 7 := by
  exact ⟨covered _ _ _,witness rfl,witness rfl⟩

/-- Use O for the deleted turn, at the price of filling its halt slot. -/
def noHole := sample (some (true,false,F)) (some (true,false,G)) (some (true,false,O))
    (some (false,true,B)) (some (true,false,G))

theorem allLive : joint noHole ∧ ∀ k, noHole k ≠ none := by
  constructor
  · intro i
    cases i <;> first | exact ⟨2,witness rfl⟩ | exact ⟨5,witness rfl⟩
  · rintro ⟨s,b⟩
    cases s <;> cases b <;> decide
end Splice100
#print axioms Splice100.noWrapNeeded
#print axioms Splice100.noGrowNeeded
#print axioms Splice100.twoLive
#print axioms Splice100.allLive
