import GoldbachPolarBridge

/-!
# First pass from relaxed tests to the uniform prime-row bound
-/

namespace PolarCoarse
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarBridge

variable {N : ℕ} {C : ℝ} {D A : Finset ℕ}

theorem room (hd : ready N D) : D.card ≤ N :=
  (card_le_card (show D ⊆ range N from fun _ hi => mem_range.mpr (hd.1 _ hi).2)).trans_eq
    (card_range _)

theorem add_error (hc : 0 ≤ C) (h : 24 ≤ log N) :
    tolerance C N + 22*sqrt N*log N ≤ tolerance (C+2) N := by
  have hl : 1 ≤ log N := by linarith
  have hp := zero_lt_one.trans_le hl
  have ht := one_le_rpow hl hc
  have hs : 1 + 22*log N ≤ log N ^ 2 := by nlinarith
  unfold tolerance
  rw [rpow_add hp C 2,Real.rpow_two,← mul_assoc]
  have hu : 22*sqrt N*log N ≤ 22*log N * (sqrt N * log N ^ C) := by
    rw [show 22*sqrt N*log N = 22*log N*sqrt N by ring]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sqrt_nonneg _) ht) (by positivity)
  nlinarith only [hu,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ sqrt N * log N ^ C)]

theorem money (hn : 0 < N) (hl : 1 ≤ log N) (hd : ready N D) :
    err (1/sqrt N) N D.card ≤ 22*sqrt N*log N := by
  have hy : 0 < sqrt N := by positivity
  have hk : (D.card:ℝ) ≤ N := Nat.cast_le.mpr (room hd)
  rw [err,div_le_iff₀ (by positivity),div_pow,one_pow,sq_sqrt (Nat.cast_nonneg _)]
  have ht : 22*sqrt N*log N*(1/sqrt N) = 22*log N := by field_simp
  rw [ht]
  have hu : 16*(1/(N:ℝ))*D.card ≤ 16 := by
    field_simp
    exact hk
  linarith

theorem first (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, ready N D →
      Fractional N D (tolerance C N) → ∃ A, Shape N D A ∧ Tests (C+2) N D A := by
  filter_upwards [eventually_ge_atTop 2,FanScale.root.eventually (eventually_ge_atTop 16),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 24)] with N hn hr hl
  change 16 ≤ sqrt N at hr
  change 24 ≤ log N at hl
  have hn' : 0 < N := by omega
  intro D hd hw
  have hs : 16*(1/sqrt N) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul];exact hr
  obtain ⟨A,ha,ht⟩ := PolarBridge.round hn (by positivity) hs hd hw
  refine ⟨A,ha,?_⟩
  intro q _ χ hq
  exact (ht _ (belongs χ hq)).trans ((add_le_add le_rfl
    (money hn' (by linarith) hd)).trans (add_error hc hl))

def factor (C : ℝ) := 4*(C+3)+1

theorem budget (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, ready N D →
      Fractional N D (tolerance C N) → (D.card:ℝ) ≤ factor C * FanScale.V N := by
  filter_upwards [first hc,FanGlobal.cardinal (C:=C+2) (by positivity)
    (H:=factor C) (by unfold factor;linarith)] with N hq hb
  intro D hd hw
  obtain ⟨A,ha,ht⟩ := hq D hd hw
  exact hb D A ha ht

end
end PolarCoarse
