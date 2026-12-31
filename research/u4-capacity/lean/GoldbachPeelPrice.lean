import GoldbachPeelUniform

/-!
# Bounding a prime product by the logarithm of the number of its factors
-/

namespace PeelPrice
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PrimeFamilies FactorLoss EulerBounds

def multiples (b p : ℕ) := UniformSieve.cell b p (p-1)

theorem class_bound {B : Finset ℕ} {b : ℕ} (hB : good B) {n : ℕ} (hn : n ∈ range b) :
    (∑ p ∈ B, if n ∈ multiples b p then log p else 0) ≤ log b := by
  let T := B.filter fun p => n ∈ multiples b p
  have ht := hB.sub (show T ⊆ B from filter_subset _ _)
  have hv : value T ∣ n+1 := by
    apply (dvd_value ht.sq (Nat.succ_ne_zero _)).mpr
    rw [ht.pf]
    intro p hp
    have hpr := ht p hp
    have hmod : n % p = p-1 := (UniformSieve.mem_cell.mp (mem_filter.mp hp).2).2
    have h₁ := Nat.mod_add_div n p
    rw [hmod] at h₁
    refine Nat.mem_primeFactors.mpr ⟨hpr,⟨n/p+1,?_⟩,Nat.succ_ne_zero _⟩
    rw [Nat.mul_succ]
    have := hpr.pos
    omega
  rw [← sum_filter,← TruncatedProducts.log_value ht]
  exact Real.log_le_log (Nat.cast_pos.mpr ht.pos) (Nat.cast_le.mpr
    ((Nat.le_of_dvd (Nat.succ_pos n) hv).trans (mem_range.mp hn)))

theorem column {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) :
    (b:ℝ) * (log p / p) ≤ (∑ n ∈ range b, if n ∈ multiples b p then log p else 0)
      + (log b + 1) := by
  have hu : (range b).filter (fun n => n ∈ multiples b p) = multiples b p := by
    ext n
    exact mem_filter.trans ⟨And.right,fun hx => ⟨(mem_filter.mp hx).1,hx⟩⟩
  rw [← sum_filter,hu,sum_const,nsmul_eq_mul]
  have h₀ := Real.log_natCast_nonneg p
  have h₁ := Real.log_natCast_nonneg b
  have h₂ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h₃ : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  rw [← mul_div_assoc,mul_div_right_comm]
  rcases le_total p b with h|h
  · have h₄ := (UniformSieve.cell_bounds (N:=b) (Nat.sub_lt hp.pos (by decide : 0 < 1))).1
    change (b:ℝ)/p - 1 ≤ (multiples b p).card at h₄
    linarith only [Real.log_le_log h₂ (Nat.cast_le.mpr h),mul_le_mul_of_nonneg_right h₄ h₀]
  have h₄ := Real.log_le_sub_one_of_pos (div_pos h₂ h₃)
  rw [Real.log_div h₂.ne' h₃.ne'] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (div_nonneg h₃.le h₂.le)
  have h₆ : (b:ℝ)/p * ((p:ℝ)/b) = 1 := by field_simp
  have h₇ := mul_le_mul_of_nonneg_right ((div_le_one h₂).mpr (Nat.cast_le.mpr h)) h₁
  linarith only [h₅,h₆,h₇,div_nonneg h₃.le h₂.le,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (multiples b p).card) h₀]

theorem weighted {B : Finset ℕ} {b : ℕ} (hB : good B) (hb : 1 ≤ b) (hc : B.card ≤ b) :
    W B ≤ 2 * log b + 1 := by
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  apply le_of_mul_le_mul_left _ hp
  rw [W,mul_sum]
  refine (sum_le_sum (fun p h => column (hB p h) hb)).trans ?_
  rw [sum_add_distrib,sum_comm (s:=B),sum_const,nsmul_eq_mul]
  have ht := sum_le_sum (fun n (hn : n ∈ range b) => class_bound hB hn)
  rw [sum_const,nsmul_eq_mul,card_range] at ht
  refine (add_le_add ht (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hc) (add_nonneg (Real.log_natCast_nonneg _) zero_le_one))).trans_eq ?_
  ring

theorem product {B : Finset ℕ} {b : ℕ} (hB : good B) (hb : 1 ≤ b) (hc : B.card ≤ b) :
    E B ≤ 16 * (1 + log b) := by
  linarith only [LogWindow.euler hB,weighted hB hb hc]

end
end PeelPrice
