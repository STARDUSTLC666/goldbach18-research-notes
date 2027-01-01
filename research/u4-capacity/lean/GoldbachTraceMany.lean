import GoldbachTraceGaps
import GoldbachTraceRange

/-!
# Many separated pairs of high conductor, for every odd twist
-/

namespace TraceMany
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceGaps TraceTwist TraceConductors TraceTail TraceReflection

theorem allowance : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
    (((low N).card:ℝ)+1) * (log N)^6 ≤ (N:ℝ)/4 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually (eventually_ge_atTop 4), RareCut.slow 6 16,
    eventually_ge_atTop 1] with N hl hs hn
  intro hz
  have hl' : (4:ℝ) ≤ log N := hl
  have hh := hs.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn)))
  have he := mul_le_mul_of_nonneg_left (show (16:ℝ) ≤ (log N)^2 by nlinarith)
    (by positivity : 0 ≤ ((low N).card:ℝ)*(log N)^6)
  linarith only [hh,he,TraceConductors.size N,Nat.cast_nonneg (α:=ℝ) N]

theorem plentiful {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), PairFrequency.admissible C N → bounded N →
      ∀ η : DirichletCharacter ℂ N, η.Odd →
        (N:ℝ) < 4 * ((separated η).card:ℝ) * (log N)^6 := by
  filter_upwards [allowance,TraceObstruction.tension hc (show (0:ℝ)<1/4 by norm_num),
    eventually_gt_atTop 1] with N hl h hn
  intro hz ha hb η he
  have hreg : regular N := fun χ hχ => hb χ (mem_filter.mp hχ).1
  have hp : 0 < (N:ℝ) := by positivity
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith only [h hz ha hreg,TraceGaps.upper hn hb he,mul_le_mul_of_nonneg_right (hl hz) hp.le]

theorem many_of_psi {C K : ℝ} (hc : 0 ≤ C) (hk : 0 < K) (h : PsiBlock.Estimate K) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), PairFrequency.admissible C N →
      ∀ η : DirichletCharacter ℂ N, η.Odd →
        (N:ℝ) < 4 * ((separated η).card:ℝ) * (log N)^6 := by
  filter_upwards [plentiful hc, all_of_psi hk h] with N ht hb
  intro hz ha
  exact ht hz ha (hb hz)

end
end TraceMany
