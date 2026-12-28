import RefillMove
/-!
Flexible entry to the Refill17 controller. Modified from the R75 files
derived from skayla2007's submission and the earlier Cryptids project.
See NOTICE for upstream attribution. This is a local result only.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Refill
open Split (trial trialCost hit)
variable (slot : Slot) {e t d p a b : ℕ} (l r : Bits)

/-- When some nontrivial divisor is in range the trial exits at a
positive mark. It need not be the greatest proper divisor of p. -/
theorem cap (sum : e+t+2=p) (lo : 2≤d) (hi : d≤e+1) (dvd : d ∣ p) :
    ∃ i, 1≤i ∧ i≤e ∧ Go (table slot) (trialCost e t) (trial e t l r) (gate p i l r) := by
  induction e generalizing t with
  | zero => omega
  | succ e ih =>
    have h := pass slot (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found slot (e+1) (t+1) l r
      rw [show e+1+(t+1)+1=p by omega] at out
      exact ⟨e+1,by omega,le_rfl,h.plus out⟩
    · rw [ite_eq_right edge]
      have ne : d ≠ e+2 := by
        rintro rfl
        rw [←sum] at dvd
        exact edge ((hit _ _).mp dvd)
      obtain ⟨i,li,ui,rest⟩ := ih (t:=t+1) (by omega) (by omega)
      have bound := Nat.mod_lt t (by omega : 0<e+2)
      have move := retry slot (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨i,li,by omega,(h.plus (move.plus rest)).time (by omega)⟩

end TM17.Refill
#print axioms TM17.Refill.cap
