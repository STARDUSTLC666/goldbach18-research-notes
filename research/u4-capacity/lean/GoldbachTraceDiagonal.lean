import GoldbachTraceParseval
import GoldbachTraceScale

/-!
# A lower bound for the diagonal and the loss from the principal character
-/

namespace TraceDiagonal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection TraceMangoldt

def primes (N : ℕ) := (points N).filter Nat.Prime
def diagonal (N : ℕ) := ∑ n ∈ points N, (Λ n)^2

theorem missing (N : ℕ) :
    TraceMangoldt.main N - ∑ p ∈ primes N, Λ p ≤ Chebyshev.psi N - Chebyshev.theta N := by
  have hi : primes N ⊆ points N := filter_subset _ _
  rw [TraceMangoldt.main,← sum_sdiff hi,add_sub_cancel_right]
  have he : ∑ n ∈ points N \ primes N, Λ n =
      ∑ n ∈ points N \ primes N, RarePowers.remnant n := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
    exact (ite_eq_right (show ¬ n.Prime from fun h => hb (mem_filter.mpr ⟨ha,h⟩))).symm
  rw [he]
  exact (sum_le_sum_of_subset_of_nonneg (fun n hn =>
    (mem_filter.mp (mem_sdiff.mp hn).1).1)
    (fun j _ _ => RarePowers.nonneg j)).trans (RarePowers.cost N)

theorem size : ∀ᶠ N : ℕ in atTop,
    (N:ℝ)/2 ≤ ∑ p ∈ primes N, Λ p ∧ TraceMangoldt.main N ≤ 2*N := by
  have hp := Chebyshev.tendsto_psi_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hp.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<9/8)),
    ht.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8<1)),
    TraceScale.main_lower (by norm_num : (0:ℝ)<1/4),eventually_gt_atTop 0] with N h g h₁ hn
  have hw : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have h₂ := (div_lt_iff₀ hw).mp (show Chebyshev.psi N/N < 9/8 from h)
  have h₃ := (lt_div_iff₀ hw).mp (show 7/8 < Chebyshev.theta N/N from g)
  constructor
  · linarith only [h₁,h₂,h₃,missing N]
  have hu : TraceMangoldt.main N ≤ Chebyshev.psi N := by
    rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg (fun n hu => mem_Icc.mpr
      ⟨Nat.zero_le n,(inside hu).2.1.le⟩) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  linarith only [hw,h₂,hu]

theorem lower : ∀ᶠ N : ℕ in atTop, (N:ℝ)*log N ≤ 8*diagonal N := by
  filter_upwards [size,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually PrimeBand.pi_bounds,
    eventually_gt_atTop 1] with N hs hp hn
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hi : primes N ⊆ PrimeBand.primes N := by
    rw [PrimeBand.primes,Nat.floor_natCast]
    intro n h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact Nat.mem_primesLE.mpr ⟨(inside ha).2.1.le,hb⟩
  have h₁ : (primes N).card * log N ≤ 2*(N:ℝ) :=
    (le_div_iff₀ hl).mp ((Nat.cast_le.mpr (card_le_card hi)).trans hp.2)
  have h₂ : ∑ p ∈ primes N, (Λ p)^2 ≤ diagonal N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h := sum_mul_sq_le_sq_mul_sq (primes N) (fun _ => (1:ℝ)) (fun p => Λ p)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  have hw := (pow_le_pow_left₀ (by positivity) hs.1 2).trans
    (h.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
  have hd : 0 ≤ diagonal N := sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  linarith only [mul_le_mul_of_nonneg_right h₁ hd,mul_le_mul_of_nonneg_right hw hl.le]

end
end TraceDiagonal
