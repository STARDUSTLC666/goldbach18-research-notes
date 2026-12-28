import SeedMean58
/-! A shifted interval contains at least half of the expected number
of coprime offsets once its length is at least one full period. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Seed58
open Finset Real
variable {a b p j k n : ℕ} {d : ℝ}

variable {m W : ℕ}

lemma period_shift (W t a : ℕ) :
    (∑ i ∈ range (W*t), test W (a+i)) = W.totient*t := by
  induction a with
  | zero => simp only [Nat.zero_add,period]
  | succ a ih =>
    have h := sum_range_succ' (fun i => test W (a+i)) (W*t)
    rw [sum_range_succ,ih] at h
    have same : test W (a+W*t) = test W (a+0) := by simp [test]
    rw [same] at h
    simp only [show ∀ i : ℕ, a+1+i=a+(i+1) by intro i;omega]
    exact (Nat.add_right_cancel h).symm

lemma window (hk : 2 ≤ k) (large : (k^(j+1)).factorial ≤ m) (a : ℕ) :
    (m:ℝ)*(1/((j:ℝ)+1)) ≤ 2*loss k * ((∑ i ∈ range m, level k j (a+i) : ℕ):ℝ) := by
  let W := (k^(j+1)).factorial
  let t := m/W
  have ht : 0 < t := Nat.div_pos large (Nat.factorial_pos _)
  have hi : W*t ≤ m := Nat.mul_div_le _ _
  have approx : m ≤ 2*(W*t) := by
    have b : W ≤ W*t := Nat.le_mul_of_pos_right _ ht
    have e : W*t+m%W=m := Nat.div_add_mod _ _
    have h := Nat.mod_lt m (show 0 < W by apply Nat.factorial_pos)
    omega
  have cost := level_density hk (j:=j) (dvd_mul_right W t)
  unfold level at *
  rw [test_sum] at cost
  have period' := period_shift W t a
  change (↑(W*t:ℕ):ℝ)*(1/((j:ℝ)+1)) ≤ loss k * ((W.totient*t:ℕ):ℝ) at cost
  rw [←period'] at cost
  have le : (∑ i ∈ range (W*t),test W (a+i)) ≤ ∑ i ∈ range m,test W (a+i) :=
    sum_le_sum_of_subset (range_mono hi)
  have lp := loss_pos hk
  calc
    _ ≤ (2*((W*t:ℕ):ℝ))*(1/((j:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast approx) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc,mul_assoc 2 (loss k)]
      exact mul_le_mul_of_nonneg_left (cost.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast le) lp.le)) (by norm_num)

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.window

