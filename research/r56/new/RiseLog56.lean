import RiseFull56
/-! Explicit uniform superlinear bounds. All lengths count elementary
steps between genuine pair configurations. No absolute head assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Rise56
open Seed56 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n : ℕ}

theorem scale {b : ℕ} (hk : b+2≤k) (t : ℕ) :
    b*deficit k t+(t+1) ≤ k^t := by
  induction t with
  | zero => simp [deficit]
  | succ t ih =>
    rw [deficit_succ,pow_succ]
    have e := Nat.mul_le_mul_right (t+1) hk
    have m := Nat.mul_le_mul_left k ih
    nlinarith

theorem scaled {b : ℕ} (hk : 4*b+2≤k)
    (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s)) :
    b*((p+q+3)*Nat.log k (p+q+3)) + (Nat.log k (p+q+3)+1) ≤ b*n+(p+q+3) := by
  let t := Nat.log k (p+q+3)
  have high := (scale hk t).trans (Nat.pow_log_le_self _ (by omega : p+q+3≠0))
  have pay := Nat.mul_le_mul_left b (all_steps v hp hq hr hs big g t)
  rw [Nat.mul_add,←Nat.mul_assoc b 4,Nat.mul_comm b 4] at pay
  exact (Nat.add_le_add_right pay (t+1)).trans (by rw [Nat.add_assoc (b*n)];exact Nat.add_le_add_left high _)

theorem general (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s)) :
    (p+q+3)*Nat.log k (p+q+3) ≤ n+4*(p+q+3) := by
  obtain ⟨h⟩ := keys v hp hq hr hs big g
  have hk := alphabet v
  let D := p+q+3
  have high := Nat.pow_log_le_self k (show D≠0 by unfold D;omega)
  have half : k^Nat.log k D < k^(Nat.log k (D/2)+2) := by
    have u : D/2 < k^(Nat.log k (D/2)+1) := Nat.lt_pow_succ_log_self hk (D/2)
    rw [show Nat.log k (D/2)+2=Nat.log k (D/2)+1+1 by omega,pow_succ]
    have := Nat.mul_le_mul_left (k^(Nat.log k (D/2)+1)) hk
    omega
  have l := (Nat.pow_lt_pow_iff_right hk).mp half
  have b := Nat.mul_le_mul_left D (show Nat.log k D ≤ Nat.log k (D/2)+1 by omega)
  have a := h.general_rate o hk (by unfold D;omega : 0<D/2) (by unfold D;omega)
  rw [Nat.mul_add,Nat.mul_one] at b
  unfold D at *
  omega

theorem eighteen {U : Machine 18} {a b : Fin 18}
    (v : Valid U a b) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run U (pair a p q) n=some (pair a r s)) :
    4*((p+q+3)*Nat.log 18 (p+q+3)) + (Nat.log 18 (p+q+3)+1) ≤ 4*n+(p+q+3) :=
  scaled (by decide) v hp hq hr hs big g

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.scaled
#print axioms Goldbach18.Rise56.general
#print axioms Goldbach18.Rise56.eighteen
