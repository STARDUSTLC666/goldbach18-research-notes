import SeedDensity58
import SeedLevels58
/-! A harmonic lower bound for the mean logarithm of the least
factor. It holds on every full period, with an explicit constant. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Seed58
open Finset Real
variable {a b p j k n : ℕ} {d : ℝ}

variable {m J : ℕ}

noncomputable def loss (k : ℕ) := exp 4 * (1+Real.log k)

lemma loss_pos (hk : 2 ≤ k) : 0 < loss k := by
  have u := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  unfold loss
  positivity

lemma level_density (hk : 2 ≤ k) (dv : (k^(j+1)).factorial ∣ m) :
    (m:ℝ)*(1/((j:ℝ)+1)) ≤ loss k * ((∑ i ∈ range m, level k j (m+i) : ℕ):ℝ) := by
  let N := k^(j+1)
  have big : 2 ≤ N := hk.trans (Nat.le_self_pow (by omega) k)
  have le := density big
  obtain ⟨t,rfl⟩ := dv
  unfold level
  rw [test_sum,Nat.cast_mul,Nat.cast_mul]
  have eq : Real.log N = ((j:ℝ)+1)*Real.log k := by
    unfold N
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
  have bound : exp 4 * (1+Real.log N) ≤ loss k * ((j:ℝ)+1) := by
    rw [eq,loss,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    linarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
  rw [←mul_div_assoc, mul_one,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (loss k * ((j:ℝ)+1) * (N.factorial.totient:ℝ)) * (t:ℝ) :=
      mul_le_mul_of_nonneg_right
        (le.trans (mul_le_mul_of_nonneg_right bound (by positivity))) (by positivity)
    _ = _ := by unfold N;ring

noncomputable def harmonic (J : ℕ) := ∑ j ∈ range J, 1/((j:ℝ)+1)

theorem mean (hk : 2 ≤ k) (hm : 2 ≤ m) (dv : (k^J).factorial ∣ m) :
    (m:ℝ)*harmonic J ≤ loss k * (mass k m:ℝ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show ((∑ j ∈ range J, ∑ i ∈ range m, level k j (m+i) : ℕ):ℝ) ≤ (mass k m:ℝ) by
      exact_mod_cast level_count hk hm J) (loss_pos hk).le)
  rw [harmonic,mul_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  apply level_density hk
  exact (Nat.factorial_dvd_factorial
    (Nat.pow_le_pow_right (by omega : 0 < k) (mem_range.mp hj))).trans dv

theorem scales (hk : 2 ≤ k) (A : ℕ) :
    ∃ J : ℕ, ∀ m : ℕ, 2 ≤ m → (k^J).factorial ∣ m → A*m < mass k m := by
  obtain ⟨J,hJ⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (loss k * (A:ℝ)))).exists
  refine ⟨J,?_⟩
  intro m hm dv
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have low : loss k * ((A:ℝ)*m) < loss k * (mass k m:ℝ) := by
    calc
      _ = (m:ℝ)*(loss k*A) := by ring
      _ < (m:ℝ)*harmonic J := mul_lt_mul_of_pos_left hJ pos
      _ ≤ _ := mean hk hm dv
  have h := lt_of_mul_lt_mul_left low (loss_pos hk).le
  exact_mod_cast h

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.mean
#print axioms Goldbach18.Seed58.scales

