import Mathlib
/-! A coarse Chebyshev bound in integer form, then a uniform bound
on the number of rows representable with a small second prime. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Seed58
open Finset Real
variable {a b p j k n : ℕ} {d : ℝ}

open Filter
variable {m J K : ℕ}

theorem chebyshev :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ L : ℕ, 2^L ≤ n → n.primeCounting*L ≤ 3*n := by
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have event := (tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le two))
  obtain ⟨K,hK⟩ := eventually_atTop.1 event
  refine ⟨K+2,?_⟩
  intro n hn L hL
  have big : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hi := hK n (by omega)
  rw [Nat.floor_natCast] at hi
  have b := (le_div_iff₀ (Real.log_pos big)).mp hi
  have eq : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow];norm_num
  rw [eq] at b
  have low := Real.log_le_log (show (0:ℝ) < 2^L by positivity)
    (show (2:ℝ)^L ≤ (n:ℝ) by exact_mod_cast hL)
  rw [Real.log_pow] at low
  have r := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg n.primeCounting)
  have cost : ((n.primeCounting:ℝ)*L)*Real.log 2 ≤ (3*(n:ℝ))*Real.log 2 := by
    linarith
  exact_mod_cast le_of_mul_le_mul_right cost two

def probes (J : ℕ) := J * Nat.log 2 J

lemma probe_le (power : 2^(256*J) ≤ m) : probes J ≤ m := by
  have le : J ≤ 2^J := (Nat.lt_two_pow_self).le
  have l : Nat.log 2 J ≤ J := Nat.log_le_self _ _
  calc
    probes J ≤ 2^J*2^J := Nat.mul_le_mul le (l.trans le)
    _ ≤ 2^(256*J) := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ m := power

theorem sparse (upper : ∀ n : ℕ, K ≤ n → ∀ L : ℕ, 2^L ≤ n → n.primeCounting*L ≤ 3*n)
    (hi : K+2 ≤ J) (power : 2^(256*J) ≤ m) :
    2*((2+4*m).primeCounting * (probes J+1).primeCounting) ≤ m := by
  have lj : 1 ≤ Nat.log 2 J := Nat.le_log_of_pow_le (by decide) (by simp;omega)
  have jb : J ≤ probes J := Nat.le_mul_of_pos_right _ lj
  have bm := probe_le power
  have large := upper (2+4*m) (by omega) (256*J) (by omega)
  have small := upper (probes J+1) (by omega) (Nat.log 2 J)
    ((Nat.pow_log_le_self _ (by omega : J ≠ 0)).trans (by omega))
  have left : (probes J+1).primeCounting ≤ 6*J := by
    apply le_of_mul_le_mul_right _ (show 0 < Nat.log 2 J by omega)
    rw [Nat.mul_assoc,←probes]
    omega
  have scaled := Nat.mul_le_mul_left (2+4*m).primeCounting left
  rw [mul_left_comm _ 6] at scaled
  rw [mul_left_comm _ 256] at large
  omega

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.chebyshev
#print axioms Goldbach18.Seed58.sparse

