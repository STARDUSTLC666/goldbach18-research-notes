import GoldbachBalanceTest

/-!
# An exponential inequality in a prescribed progression
-/

namespace BalanceRow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitRow DeficitDensity BalanceMask BalanceLevels BalanceTune BalanceTest
  ProductCosts PrimeFamilies
open MarkedUniform (levelZ)

theorem normalize {C : ℝ} {N m : ℕ} (hc : 0 ≤ C) (h : Ready N) (hm : 1 ≤ m)
    (s : ℝ) (hs : 0 ≤ s) :
    ProductCosts.factor C * volume N * (2 * AvoidRows.density (usable N m) zeros * s / m) ≤
      DeficitRow.price C N m * s := by
  have hh : DeficitMass.valid ∅ zeros := by simp [DeficitMass.valid]
  have he := DeficitRow.simplify hc h.hl h.hll h.hL hm (empty_subset _) hh
  have h₀ : ProductProfile.blocked ∅ zeros = zeros := by funext p; simp [ProductProfile.blocked,zeros]
  simp only [h₀,remaining,prod_empty,mul_one] at he
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he hs)

theorem remove {u s w q e : ℝ} (hs : 1 ≤ s) (he : 0 ≤ e)
    (h₁ : u * s^2 ≤ 4*w) (h₂ : w ≤ q*s + 5*e) :
    u * s ≤ 4*q + 20*e := by
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hs)
  linarith only [h₁,h₂,le_mul_of_one_le_right he hs]

theorem row {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → FreeCoverage.rough (levelZ N) U →
    ∀ d < N, d ∉ ProductException.exceptional C N A →
    ∀ m, permitted N m → ProductCount.row m d U →
      U.card * score N m U ≤ 4 * DeficitRow.price C N m + 20 * (SliceTail.err N / m) := by
  filter_upwards [eventually_ready,BalanceTransfer.estimate hc] with N h hh
  intro D A hs ht U hU hu d hd hd' m hm hr
  have hv := BalanceSieve.valid N m
  have hl := zero_lt_one.trans_le h.hl
  have hl' := zero_lt_one.trans_le h.hll
  have hp : 0 ≤ ProductCosts.factor C * volume N := by
    unfold ProductCosts.factor volume
    positivity
  have hi := hh D A hs ht U hU d hd hd' m hm.1 hm.2.1 hm.2.2 hr _ hv.1.pos
    (ClassLift.coprime _ _) _ (BalanceTest.short h m U) (BalanceTest.nonneg h m U)
    (BalanceTest.second h m U)
  refine remove (bounds h m U).1 (by unfold SliceTail.err; positivity)
    (BalanceTest.lower h m hu) ?_
  rw [← mul_div_assoc]
  exact hi.trans (add_le_add ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (BalanceTest.first h m U) (Nat.cast_nonneg _)) hp).trans
    (normalize hc h hm.1 _ (exp_pos _).le)) le_rfl)

end
end BalanceRow
