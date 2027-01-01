import GoldbachArcDisk

/-!
# Choosing the number of dyadic powers from the angular resolution
-/

namespace ArcLength
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ProfileDivisors

theorem allowed {N j : ℕ} (hj : (j:ℝ) ≤ log N / 16) :
    2^j ≤ level N ^ 3 := by
  have he : ((2^j:ℕ):ℝ) ≤ exp (log N/16) := by
    push_cast
    calc
      (2:ℝ)^j = exp ((j:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ exp (log N/16) := by
        apply Real.exp_le_exp.mpr
        have hl : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
        exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hl).trans hj
  have ha : 2^j ≤ level N := Nat.le_floor he
  have hb : 1 ≤ level N := le_trans (Nat.one_le_pow _ _ (by decide)) ha
  exact ha.trans (le_self_pow₀ hb (by decide))

theorem fixed (H : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ range H, 2^j ≤ level N ^ 3 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (16*(H:ℝ)))] with N hn
  intro j hj
  change 16*(H:ℝ) ≤ log N at hn
  apply allowed
  linarith only [hn,Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hj).le]

def depth (N : ℕ) (δ : ℝ) := ⌊log N / (16+2*δ*log N)⌋₊ + 1

theorem scale_choice {N : ℕ} {δ : ℝ} (h : 0 ≤ δ) :
    1 ≤ depth N δ ∧ log N ≤ (depth N δ:ℝ) * (16+2*δ*log N) ∧
    (∀ j ∈ range (depth N δ), 2^j ≤ level N ^ 3) ∧
    (∀ j ∈ range (depth N δ), (j:ℝ)*δ ≤ 1/2) := by
  have hl := Real.log_natCast_nonneg N
  have hp : 0 < 16 + 2*δ*log N := by positivity
  have he (j : ℕ) (hj : j ∈ range (depth N δ)) :
      (j:ℝ)*(16+2*δ*log N) ≤ log N := by
    have hv : j ≤ ⌊log N / (16+2*δ*log N)⌋₊ := Nat.le_of_lt_succ (mem_range.mp hj)
    exact (le_div_iff₀ hp).mp ((Nat.cast_le.mpr hv).trans (Nat.floor_le (by positivity)))
  refine ⟨Nat.succ_pos _,?_,?_,?_⟩
  · rw [depth,Nat.cast_add,Nat.cast_one]
    exact (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _) |>.le
  · intro j hj
    apply allowed
    linarith only [he j hj,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (mul_nonneg h hl)]
  intro j hj
  rcases hl.eq_or_lt with hz|hz
  · have h₀ := he j hj
    rw [← hz] at h₀
    have hj' : (j:ℝ) = 0 := by linarith only [h₀,Nat.cast_nonneg (α:=ℝ) j]
    rw [hj',zero_mul]
    norm_num
  apply le_of_mul_le_mul_right _ hz
  linarith only [he j hj,Nat.cast_nonneg (α:=ℝ) j]

end
end ArcLength
