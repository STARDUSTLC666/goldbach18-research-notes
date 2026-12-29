import OnePass
import OrbitBase
/-! Ten binary states, one mark. The output state coincides with
one of the ten trial controls. The behavior on that output depends
on the state chosen. All twenty actions are defined. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.TenCore
open ColorCore Orbit
open Split (mark testTime Marker)

def color (g : Bool) : Code := ⟨true,true,true,false,g,g⟩
def tags (d : Fin 10) : Labels 10 := ⟨0,1,d,2,3,4,5,6,7,8,9⟩

def machine (g : Bool) (d : Fin 10) : Machine 10
  | 0 => (some (true,true,6),some (true,true,0))
  | 1 => (some (false,false,8),some (g,true,1))
  | 2 => (some (g,true,2),some (true,false,8))
  | 3 => if g then (some (false,false,4),some (false,false,3))
         else (some (false,false,3),some (false,false,4))
  | 4 => (some (true,false,4),some (true,false,5))
  | 5 => (some (false,true,0),some (true,true,7))
  | 6 => (some (!g,true,9),some (g,true,d))
  | 7 => (some (!g,true,2),some (false,true,7))
  | 8 => if g then (some (false,true,1),some (true,false,3))
         else (some (true,false,3),some (true,true,1))
  | _ => (some (g,true,9),some (g,true,1))

theorem rules (g : Bool) (d : Fin 10) : Rules (color g) (tags d) (machine g d) := by
  cases g <;> constructor <;> rfl

theorem total (g : Bool) (d : Fin 10) (x : Config 10) (t : ℕ) :
    ∃ y, run (machine g d) x t=some y := by
  have all : ∀ b : Bool, ∀ z s : Fin 10, ∀ c : Bool, act (machine b z) s c≠none := by
    decide +kernel
  exact totalRun (all g d) x t

def input (n : ℕ) : Config 10 := (0,fun i : ℤ => decide (i=(n:ℤ)))
def start (e : ℕ) := R (k:=10) 0 [false] (zero (e+2) [true,false])
def outcome (g : Bool) (d : Fin 10) (n a : ℕ) :=
  gate (color g) (tags d) n a [] []
def clock (n : ℕ) := n+1+testTime n

theorem coords (e : ℕ) : view (start e)=input (e+2) := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [input,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    exact iff_of_false (by change ¬[false][j]?.getD false=true;cases j <;> simp) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (by change ¬false=true;decide) (by omega)
    | succ j =>
      change (zero (e+1) (one 1 (zero 1 [])))[j]?.getD false=true ↔ _
      simp only [one,zero,read_rep]
      simp
      omega

theorem setup (g : Bool) (d : Fin 10) (e : ℕ) :
    Go (machine g d) (e+3) (start e) (trial (color g) (tags d) e 0 [] []) := by
  let w := [!g,true,false]
  have a : Go (machine g d) 2 (start e) (R 9 w (zero e [true,false])) := rfl
  have b := Go.sweepR (show act (machine g d) 9 false=some (g,true,9) from rfl)
    e w [true,false]
  have c : Go (machine g d) 1 (R 9 (rep g e w) [true,false])
      (trial (color g) (tags d) e 0 [] []) := rfl
  exact ((a.plus b).plus c).time (by omega)

variable {n t a : ℕ}

theorem result (g : Bool) (d : Fin 10) (hn : 2≤n) :
    Marker n (mark n) ∧
      run (machine g d) (input n) (clock n)=some (view (outcome g d n (mark n))) := by
  obtain ⟨e,rfl⟩ : ∃ e,n=e+2 := ⟨n-2,by omega⟩
  obtain ⟨m,h⟩ := test (rules g d) (n:=e+2) (by omega) [] []
  rw [show e+2-2=e by omega] at h
  rw [←coords e]
  exact ⟨m,iterate_sound ((setup g d e).plus h)⟩

theorem primeResult (g : Bool) (d : Fin 10) (hp : n.Prime) :
    run (machine g d) (input n) (clock n)=some (view (outcome g d n 0)) := by
  obtain ⟨m,h⟩ := result g d hp.two_le
  rwa [m.zero.mpr hp] at h

theorem compositeResult (g : Bool) (d : Fin 10) (hn : 2≤n) (bad : ¬n.Prime) :
    ∃ a, Marker n (a+1) ∧
      run (machine g d) (input n) (clock n)=some (view (outcome g d n (a+1))) := by
  obtain ⟨m,h⟩ := result g d hn
  have ne : mark n≠0 := fun e => bad (m.zero.mp e)
  obtain ⟨a,e⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
  rw [e] at m h
  exact ⟨a,m,h⟩

end TM17.TenCore
#print axioms TM17.TenCore.total
#print axioms TM17.TenCore.result
