import SoloPort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Exact quadratic costs of a one-mark start and the odd-distance branch. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 5000
namespace TM17.Solo.Port
open Split (sweepCost passCost trialCost)

theorem sweepOne (t : ℕ) : sweepCost 0 t=t^2+10*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sweepCost,ite_eq_left (Nat.mod_one t),ih]
    ring

theorem sweepTwo (k : ℕ) : sweepCost 1 (2*k)=4*k^2+20*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,sweepCost,
      ite_eq_left (by omega : (2*k+1)%(1+1)=1),sweepCost,
      ite_eq_right (by omega : (2*k)%(1+1)≠1),show 2*k%(1+1)=0 by omega,ih]
    ring

theorem evenCost (k : ℕ) : launchCost (2*k+2)=(2*k+2)^2+13*(2*k+2)+47 := by
  unfold launchCost charge rewindTime
  rw [show 2*k+2-1=2*k+1 by omega,trialCost,
    ite_eq_left (by omega : (2*k+1)%(0+2)=0+1),passCost,sweepCost,
    ite_eq_right (by omega : (2*k)%(1+1)≠1),show 2*k%(1+1)=0 by omega,sweepTwo]
  rw [show 2*k+2+2-1=2*k+3 by omega]
  simp only [←Nat.add_assoc,show ∀ a : ℕ, a+4-1=a+3 by intro;omega]
  ring

theorem oddCost (k : ℕ) : charge (2*k+1)=2*(2*k+1)^2+20*(2*k+1)+30 := by
  unfold charge
  rw [Nat.add_sub_cancel,trialCost,ite_eq_right (by omega : (2*k)%(0+2)≠0+1),
    trialCost,passCost,passCost,sweepTwo,sweepOne]
  simp only [←Nat.add_assoc,show ∀ a : ℕ, a+4-1=a+3 by intro;omega]
  ring

variable {d : ℕ}
theorem launchAt (hd : 2≤d) (even : 2∣d) :
    run table (seedAt d) (d^2+13*d+47)=some (row (d+4)) := by
  obtain ⟨k,e⟩ : ∃ k, d=2*k+2 := ⟨d/2-1,by omega⟩
  have r := evenStep hd even
  rwa [e,evenCost,←e] at r

theorem growAt (hd : 2≤d) (odd : d%2=1) :
    run table (ready d) (2*d^2+20*d+30)=some (ready (d+2)) := by
  obtain ⟨k,e⟩ : ∃ k, d=2*k+1 := ⟨d/2,by omega⟩
  have r := oddStep hd odd
  rwa [e,oddCost,←e] at r

theorem supportAt (d : ℕ) : Repeat.inside (seedAt d) d 0 := by
  intro i h
  change decide (i= -(d:ℤ))=true at h
  rw [decide_eq_true_eq] at h
  omega

theorem window (d : ℕ) :
    (ready d).2 (.negSucc d)=true ∧ (ready d).2 2=true := by
  refine ⟨?_,rfl⟩
  change (one (d-0+1) [false,false])[d]?.getD false=true
  rw [read_rep]
  exact .inl ⟨by omega,rfl⟩

theorem oddArrive (hd : 2≤d) (odd : d%2=1) (k : ℕ) :
    ∃ t, run table (seedAt d) t=some (ready (d+2*k)) := by
  induction k with
  | zero => exact ⟨_,headStart hd⟩
  | succ k ih =>
    obtain ⟨t,h⟩ := ih
    have g := growAt (by omega : 2≤d+2*k) (by omega)
    refine ⟨t+(2*(d+2*k)^2+20*(d+2*k)+30),?_⟩
    rw [run_add,h,Option.bind_some,show d+2*(k+1)=d+2*k+2 by omega]
    exact g

theorem oddInjective (hd : 2≤d) (odd : d%2=1) :
    Function.Injective (run table (seedAt d)) := by
  have no {i j : ℕ} (lt : i<j) (e : run table (seedAt d) i=run table (seedAt d) j) : False := by
    obtain ⟨_,g⟩ := oddArrive hd odd j
    obtain ⟨l,r⟩ := window (d+2*j)
    have h := Repeat.speed (supportAt d) lt e g l r
    omega
  intro i j h
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (no lt h).elim
  · exact eq
  exact (no gt h.symm).elim

end TM17.Solo.Port
#print axioms TM17.Solo.Port.launchAt
#print axioms TM17.Solo.Port.growAt
#print axioms TM17.Solo.Port.oddInjective
