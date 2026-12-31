import GoldbachRowIncidence

/-!
# Exceptional entries counted with the multiplicity of all selected rows
-/

namespace RowRare
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence PairedAsymptotic

def outside (C : ℝ) (N : ℕ) (A : Finset ℕ) := A \ core (C+264) N A

theorem size {C : ℝ} {N : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hb : (smoothScale (C+264) N)^3 ≤ sqrt N) :
    ((outside C N A).card:ℝ) ≤ 2*N/(log N)^268 := by
  have hp := zero_lt_one.trans_le hl
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hy := (price (show 0 ≤ C+264 by positivity) hl hN).1
  have h₁ := (price hc hl hN).2
  have h₂ : lower (C+264) N = lower C N / (log N)^264 := by
    unfold lower smoothScale
    rw [Real.rpow_add hp]
    norm_num
    ring
  refine (WeightedCore.outside hs ht hy hl hb).trans ?_
  rw [h₂,div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right h₁ (by positivity)).trans_eq (by field_simp)

theorem hits {N : ℕ} {B I : Finset ℕ} (hn : 1 ≤ N) (hl : 8 ≤ log N)
    (hB : B ⊆ range N) (hb : (B.card:ℝ) ≤ 2*N/(log N)^268)
    (hi : I ⊆ mods N) (r : ℕ → ℕ) :
    (∑ n ∈ B, times I r n) ≤ N/(log N)^100 := by
  have hp : 0 < log N := by linarith
  have h := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (times I r)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have h₁ := (sum_le_sum_of_subset_of_nonneg (f:=fun n => times I r n^2) hB
    (fun _ _ _ => sq_nonneg _)).trans (RowIncidence.square hn hi r)
  have h₂ : 4*(1+log N)^4 ≤ (log N)^68 := by
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+log N)
      (by linarith only [hl] : 1+log N ≤ 2*log N) 4
    have h₄ : 4*(2:ℝ)^4 ≤ (log N)^64 :=
      (show 4*(2:ℝ)^4 ≤ 8^2 by norm_num).trans
        ((pow_le_pow_left₀ (by norm_num) hl 2).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ log N) (by decide)))
    refine (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [mul_pow,← mul_assoc,show (68:ℕ) = 64+4 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right h₄ (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  refine (h.trans (mul_le_mul hb h₁ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans ?_
  calc
    _ = ((N:ℝ)^2/(log N)^268)*(4*(1+log N)^4) := by ring
    _ ≤ ((N:ℝ)^2/(log N)^268)*(log N)^68 := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by field_simp

theorem total {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ I ⊆ mods N, ∀ r : ℕ → ℕ,
      (∑ n ∈ outside C N A, times I r n) ≤ N/(log N)^100 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileSquares.asymptotics,hg.eventually (eventually_ge_atTop 8),
    scale_bound (C+264)] with N h hl hb
  intro D A hs ht I hi r
  have hsub : outside C N A ⊆ range N := fun n h' =>
    mem_range.mpr (hs.2.1 n (mem_sdiff.mp h').1).2.1
  exact hits h.1 hl hsub (size hc h.1 h.2.1 hs ht hb) hi r

end
end RowRare
