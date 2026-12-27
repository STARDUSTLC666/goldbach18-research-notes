import WeightedSpan
/-! Convert the spread of genuine loss layers to a strict improvement
over the exponent 39/8. The power of two stays factored throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 200000
namespace Gold32
open Finset Frontier
variable {d u n q C : ℕ}

private lemma rounding (d k : ℕ) : (d+1)^k*(d-k) ≤ d^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases big : d≤k+1
    · rw [Nat.sub_eq_zero_of_le big,mul_zero]
      exact Nat.zero_le _
    have a : (d+1)*(d-(k+1)) ≤ (d-k)*d := by
      rw [show d-k=d-(k+1)+1 by omega,add_mul,add_mul,one_mul,one_mul]
      rw [Nat.mul_comm d]
      omega
    calc
      (d+1)^(k+1)*(d-(k+1)) = (d+1)^k*((d+1)*(d-(k+1))) := by rw [pow_succ,mul_assoc]
      _ ≤ (d+1)^k*((d-k)*d) := Nat.mul_le_mul_left _ a
      _ = (d+1)^k*(d-k)*d := by rw [mul_assoc]
      _ ≤ d^(k+1)*d := Nat.mul_le_mul_right _ ih
      _ = d^(k+1+1) := (pow_succ _ _).symm

private lemma round_once (pd : 0<d) (small : 2*q≤d) : (d+1)^q ≤ 2*d^q := by
  apply Nat.le_of_mul_le_mul_right _ pd
  calc
    (d+1)^q*d ≤ (d+1)^q*(2*(d-q)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((d+1)^q*(d-q)) := by ring
    _ ≤ 2*d^(q+1) := Nat.mul_le_mul_left _ (rounding d q)
    _ = 2*d^q*d := by rw [pow_succ,mul_assoc]

theorem power_from_gain (small : 2*(q+1)≤d) (up : n^8 < 2^4000*(d+1)^39)
    (gain : d^(q+1)<(2*u)^q) :
    n^(8*(q+1)) < (2^4039)^(q+1)*u^(39*q) := by
  have b : (d+1)^(q+1) ≤ 2^(q+1)*u^q := by
    have a := (round_once (by omega : 0<d) small).trans (Nat.mul_le_mul_left _ gain.le)
    rw [mul_pow,←mul_assoc,←pow_succ'] at a
    exact a
  calc
    _ = (n^8)^(q+1) := by rw [pow_mul]
    _ < (2^4000*(d+1)^39)^(q+1) :=
      (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero q)).mpr up
    _ = (2^4000)^(q+1)*((d+1)^(q+1))^39 := by
      rw [mul_pow,←pow_mul (d+1),Nat.mul_comm 39,pow_mul]
    _ ≤ (2^4000)^(q+1)*(2^(q+1)*u^q)^39 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 39)
    _ = (2^4039)^(q+1)*u^(39*q) := by
      rw [mul_pow (2^(q+1)) (u^q),←mul_assoc,←pow_mul 2 (q+1),Nat.mul_comm (q+1),
        pow_mul 2 39,←mul_pow,←pow_add,←pow_mul u,Nat.mul_comm q 39]

theorem spread_power (hd : 2^4000≤d) (up : n^8<2^4000*(d+1)^39)
    (cp : 0<C) (cu : C≤390000) (m : 1≤(C:ℚ)*mass (active n d u)) :
    n^(8*(2*C+1)) < 2^4039*(2^4039*u^39)^(2*C) := by
  rw [mul_pow,←mul_assoc,←pow_succ',←pow_mul u]
  have small : 2*(2*C+1)≤d := by
    apply le_trans _ hd
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by decide : 21≤4000))
    omega
  exact power_from_gain small up (active_gain (by omega : 2≤d) cp m).2.1

private theorem small_size (hq : 390000≤q) (lo : n<2^20000) (v : n^8<2^4000*u^39) :
    n^(8*(q+1)) < 2^4039*(2^4039*u^39)^q := by
  have t : n^8 < 2^4039*(2^39)^q := by
    apply ((Nat.pow_lt_pow_iff_left (by decide : (8:ℕ)≠0)).mpr lo).trans_le
    rw [←pow_mul,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0<2^4000*u^39 := (Nat.zero_le _).trans_lt v
  calc
    _ = n^8*(n^8)^q := by rw [pow_mul,pow_succ']
    _ ≤ n^8*(2^4000*u^39)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v.le _)
    _ < 2^4039*(2^39)^q*(2^4000*u^39)^q := Nat.mul_lt_mul_of_pos_right t (pow_pos pos _)
    _ = _ := by rw [mul_assoc,←mul_pow,←mul_assoc (2^39),←pow_add]

theorem upper_spread (ev : n%2=0) (l : Last n u) :
    n^(8*(2*390000+1)) < 2^4039*(2^4039*u^39)^(2*390000) := by
  by_cases lo : 2^20000≤n
  · obtain ⟨d,hd,_,up,_,m,_⟩ := active_spread ev lo l
    exact spread_power (C:=390000) hd up (by decide) le_rfl (by exact_mod_cast m)
  exact small_size (by decide) (by omega) (New18.upper39 ev l)

theorem upper_spread_three (ev : n%2=0) (l : Last n u) (h3 : n%3=0) :
    n^(8*(2*195000+1)) < 2^4039*(2^4039*u^39)^(2*195000) := by
  by_cases lo : 2^20000≤n
  · obtain ⟨d,hd,_,up,_,m,_⟩ := active_spread_three ev lo l h3
    exact spread_power (C:=195000) hd up (by decide) (by decide) (by exact_mod_cast m)
  exact small_size (by decide) (by omega) (New18.upper39 ev l)

end Gold32
#print axioms Gold32.power_from_gain
#print axioms Gold32.spread_power
#print axioms Gold32.upper_spread
#print axioms Gold32.upper_spread_three
