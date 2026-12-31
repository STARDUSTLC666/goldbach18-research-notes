import GoldbachRareMean
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMean
import Conjectures.EmberEdisonNumberTheory.LixiangGoldbachExceptionalSet.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryPrimePowers

/-!
# An unconditional exceptional set independent of the fixed U4 exponent
-/

namespace RareSparse
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open LixiangAnalyticNumberTheory.AdditiveNumberTheory RareMean RarePowers

theorem analytic : Controlled goldbachBinarySingularSeries := by
  refine ⟨fun _ he hn => one_le_goldbachBinarySingularSeries_of_even he hn,?_⟩
  intro k
  have he : weighted = goldbachBinaryWeighted :=
    funext fun n => (goldbachBinaryWeighted_eq_sum n).symm
  unfold deviation major
  rw [he]
  exact goldbachBinaryWeighted_mean_isBigO k

theorem sparse (k : ℕ) : (fun X : ℕ => ((targets X).card:ℝ)) =O[atTop]
    (fun X : ℕ => (X:ℝ)/(log X)^k) :=
  RareMean.savings analytic k

theorem all_exponents (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((targets X).card:ℝ) ≤ (X:ℝ)/(log X)^k := by
  obtain ⟨D,_,hd⟩ := (sparse (k+1)).exists_pos
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hd,hlog.eventually (eventually_ge_atTop D),eventually_gt_atTop 1]
    with X h he hx
  have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (show D ≤ log X from he)
    (by positivity : (0:ℝ) ≤ X/(log X)^(k+1))).trans_eq ?_)
  rw [pow_succ]
  field_simp

theorem obstruction {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      weak N ∧ ∀ X ≥ N, N ∈ targets X := by
  filter_upwards [RareCut.restriction hc,eventually_gt_atTop 0] with N h hn
  intro he D A hs ht
  have hw := h ⟨he,D,A,hs,ht⟩
  exact ⟨hw,fun _ h' => mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,h'⟩,hw⟩⟩

end
end RareSparse
