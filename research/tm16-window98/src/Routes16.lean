import Exhaust16
/-! Positive local constructions when P1 can also be changed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Ports16
open S
structure Detour where
  e0 : Act
  j0 : Act
  j1 : Act
  q1 : Act
  p1 : Act
  outer : Nat
  inner : Nat
def Detour.table (w : Detour) (v r : Bool) : Table
  | (E,false) => w.e0
  | (J,false) => w.j0
  | (J,true) => w.j1
  | (Q,true) => w.q1
  | (P,true) => w.p1
  | k => merged v r k

def examples : List Detour := [
  ⟨some (false,false,J), some (true,true,P), some (false,true,P), some (false,true,P), some (false,true,E), 11, 3⟩,
  ⟨some (false,false,J), some (true,true,P), some (true,true,Q), some (false,true,P), some (false,true,E), 11, 5⟩,
  ⟨some (true,false,J), some (false,true,J), some (true,true,P), some (false,true,E), some (false,false,E), 13, 5⟩,
  ⟨some (true,false,J), some (false,true,P), some (false,true,Q), some (false,false,J), some (false,true,E), 7, 5⟩,
  ⟨some (true,false,J), some (false,true,P), some (false,true,Q), some (true,false,Q), some (false,true,E), 7, 3⟩,
  ⟨some (true,false,J), some (false,true,P), some (true,true,Q), some (false,false,E), some (false,true,E), 7, 5⟩,
  ⟨some (true,false,J), some (false,true,P), some (true,true,Q), some (false,false,J), some (false,true,E), 7, 7⟩,
  ⟨some (true,false,J), some (false,true,Q), some (false,true,P), some (false,true,E), some (true,false,Q), 7, 3⟩,
  ⟨some (true,false,J), some (false,true,Q), some (true,true,P), some (false,true,E), some (false,false,E), 7, 5⟩]
def actRun (m : Table) (c : Cfg) : Nat → Option Cfg
 | 0 => some c
 | t+1 => if out c then none else (move c (m (key c))).bind fun d => actRun m d t

theorem runs {m : Table} {c y : Cfg} {n : Nat} (h : actRun m c n = some y) :
    reaches m y c n := by
  induction n generalizing c with
  | zero => exact Option.some.inj h
  | succ n ih =>
    simp only [actRun] at h
    split at h
    next => contradiction
    next ne =>
      cases t : move c (m (key c)) with
      | none => simp [t] at h
      | some d =>
        rw [t] at h
        exact ⟨Bool.eq_false_iff.mpr ne,d,t,ih h⟩

def correct (v r : Bool) (w : Detour) : Bool :=
  actRun (w.table v r) (start false) w.outer == some (goal false) &&
  actRun (w.table v r) (start true) w.inner == some (goal true)
theorem checked (v r : Bool) : examples.all (correct v r) = true := by
  cases v <;> cases r <;> decide +kernel

theorem detour (v r : Bool) (w : Detour) (hw : w ∈ examples) :
    reaches (w.table v r) (goal false) (start false) w.outer ∧
    reaches (w.table v r) (goal true) (start true) w.inner := by
  have h := List.all_eq_true.mp (checked v r) w hw
  simp [correct] at h
  exact ⟨runs h.1,runs h.2⟩
end Ports16
#print axioms Ports16.detour
