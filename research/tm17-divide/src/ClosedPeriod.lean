import TenComposite
import Mathlib.Tactic.Ring
/-! Closed formula for the least positive return spacing. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.TenCore.Composite
open Split Orbit

theorem fragment (e k j : ℕ) (le : j≤e) :
    sweepCost e (k*(e+1)+j)=sweepCost e (k*(e+1))+j*(2*((k+1)*(e+1))+5) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have r : (k*(e+1)+j)%(e+1)=j := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    have a : k*(e+1)+j+1+(e-j-1)=(k+1)*(e+1)-1 := by
      rw [Nat.succ_mul];omega
    rw [← Nat.add_assoc,sweepCost,ih (by omega),r,ite_eq_right (by omega : j≠e),a,Nat.succ_mul j]
    have pos : 0<(k+1)*(e+1) := Nat.mul_pos (by omega) (by omega)
    omega

theorem blocks (e k : ℕ) :
    sweepCost e (k*(e+1))=k*(k+1)*(e+1)^2+7*k*(e+1)+2*k := by
  induction k with
  | zero => simp [sweepCost]
  | succ k ih =>
    have r : (k*(e+1)+e)%(e+1)=e := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
    rw [show (k+1)*(e+1)=k*(e+1)+e+1 by ring,sweepCost,
      fragment e k e le_rfl,ih,r,ite_eq_left rfl]
    ring

def length (n : ℕ) := (n-n/n.minFac)*(n+6)+2*(n.minFac-2)

theorem closed {n : ℕ} (hn : 2≤n) : period n=length n := by
  have h := (result false 9 hn).1
  have b := (Nat.minFac_prime (by omega : n≠1)).two_le
  obtain ⟨k,hk⟩ : ∃ k,n.minFac=k+2 := ⟨n.minFac-2,by omega⟩
  generalize he : mark n=e at *
  have size : n/n.minFac=e+1 := h.size.symm
  have nn : n=(k+2)*(e+1) := by
    rw [←hk,←size,Nat.mul_comm,Nat.div_mul_cancel (Nat.minFac_dvd n)]
  have s : n-e-2=k*(e+1)+e := by
    rw [nn,Nat.add_mul]
    omega
  have t : n-(e+1)=k*(e+1)+e+1 := by omega
  unfold period length OnePass.cost passCost
  rw [he,s,fragment e k e le_rfl,blocks,size,t,hk,Nat.add_sub_cancel,nn]
  ring

theorem returnSpacing {n d : ℕ} (hn : 2≤n) (pos : 0<d) :
    Returns P (input n) d ↔ ¬n.Prime ∧ length n∣d := by
  rw [periodIff hn pos,closed hn]

end TM17.TenCore.Composite
#print axioms TM17.TenCore.Composite.closed
#print axioms TM17.TenCore.Composite.returnSpacing
