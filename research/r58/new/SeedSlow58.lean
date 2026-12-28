import SeedLayer58
import SeedWindow58
/-! Every sufficiently long ordinary segment in the balanced part of a
suitable row costs an arbitrary linear multiple per update on average.
The arithmetic period is independent of the transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed58
open Seed57 Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m N H W J : ℕ}

theorem harmonic_bound (hk : 2 ≤ k) (ha : 1 ≤ a) (high : a+m+2 ≤ N)
    (dv : (k^J).factorial ∣ N) (wide : (k^J).factorial ≤ m) :
    (m:ℝ)*harmonic J ≤ 2*loss k * (totalWeight k N a m:ℝ) := by
  have pos := loss_pos hk
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show ((∑ j ∈ range J, ∑ i ∈ range m, level k j (a+1+i) : ℕ):ℝ) ≤
      (totalWeight k N a m:ℝ) by exact_mod_cast layers hk ha high dv) (by positivity))
  rw [harmonic,mul_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  apply window hk
  exact (Nat.factorial_le (Nat.pow_le_pow_right (by omega : 0 < k) (mem_range.mp hj))).trans wide

theorem threshold (hk : 2 ≤ k) (A : ℕ) :
    ∃ W : ℕ, 0 < W ∧ ∀ N a m : ℕ, W ∣ N → W ≤ m → 1 ≤ a → a+m+2 ≤ N →
      A*m < totalWeight k N a m := by
  obtain ⟨J,hJ⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop (2*loss k * (A:ℝ)))).exists
  refine ⟨(k^J).factorial,Nat.factorial_pos _,?_⟩
  intro N a m dv wide ha high
  have po := (Nat.factorial_pos _).trans_le wide
  have pos : 0 < (m:ℝ) := by exact_mod_cast po
  have low : 2*loss k * ((A:ℝ)*m) < 2*loss k * (totalWeight k N a m:ℝ) := by
    calc
      _ = (m:ℝ)*(2*loss k*A) := by ring
      _ < (m:ℝ)*harmonic J := mul_lt_mul_of_pos_left hJ pos
      _ ≤ _ := harmonic_bound hk ha high dv wide
  have p := loss_pos hk
  have h := lt_of_mul_lt_mul_left low (by positivity)
  exact_mod_cast h

def Slow (M : Machine k) (o : Fin k) (N a m A : ℕ) :=
  ∃ n, run M (pair o (a+m) (N-(a+m))) n=some (pair o a (N-a)) ∧ A*N*m < n

theorem slow (hk : 2 ≤ k) (A : ℕ) :
    ∃ W : ℕ, 0 < W ∧ ∀ N a m : ℕ, W ∣ N → W ≤ m → 1 ≤ a → a+m+2 ≤ N →
      N ≤ 4*(a+1) → N ≤ 4*(N-(a+m)) → Clear (a+m) (N-(a+m)) a →
      ∀ (M : Machine k) (o z : Fin k), Valid M o z → Slow M o N a m A := by
  obtain ⟨W,pw,f⟩ := threshold hk (4*A+overhead k)
  refine ⟨W,pw,?_⟩
  intro N a m dv wide ha high l r clear M o z v
  let H := min (a+1) (N-(a+m))
  have pos : 0 < H := by unfold H;omega
  have bal : N ≤ 4*H := by unfold H;omega
  obtain ⟨t,g,time⟩ := chain v ha high (min_le_left _ _) (min_le_right _ _) clear
  have c := Nat.mul_lt_mul_of_pos_left (f N a m dv wide ha high) pos
  rw [show H*((4*A+overhead k)*m) = A*(4*H)*m + H*overhead k*m by ring] at c
  have := Nat.mul_le_mul_right m (Nat.mul_le_mul_left A bal)
  exact ⟨t,g,by unfold H at *;omega⟩

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.harmonic_bound
#print axioms Goldbach18.Seed58.threshold
#print axioms Goldbach18.Seed58.slow

