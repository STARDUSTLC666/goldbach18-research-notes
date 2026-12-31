import GoldbachBalanceRobust

/-!
# Uniform U4-scale tail bound for observed total variation on untrimmed inputs
-/

namespace BalanceOriginal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitFull DeficitClean DeficitRow BalanceRobust BalanceTail PairedAsymptotic
  DivisorMoments

def constant (C : ℝ) := BalanceUniform.constant C + 5

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < constant C := by
  unfold constant
  linarith only [BalanceUniform.positive hc]

theorem count (m : ℕ) (hm : 1 ≤ m) (U : Finset ℕ) :
    ∑ r ∈ range m, ((fiber m r U).card:ℝ) = U.card := by
  have hi : ∀ n ∈ U, n % m ∈ range m := fun n _ => mem_range.mpr (Nat.mod_lt n hm)
  have h := sum_fiberwise_of_maps_to (g:=fun n => n % m) hi (fun _ => (1:ℝ))
  simpa [fiber] using h

theorem debit {N m : ℕ} (hm : 1 ≤ m) (C : ℝ) (A U : Finset ℕ) :
    ((heavy C N A m U).card:ℝ) ≤ log N * debris C N A U := by
  have hp := log_natCast_nonneg N
  unfold debris
  rw [← count m hm,← count m hm (U ∩ omitted C N A),mul_sum]
  refine sum_le_sum fun r _ => ?_
  have h₀ : fiber m r (U ∩ omitted C N A) = fiber m r U ∩ omitted C N A := by
    ext n
    simp [fiber,and_assoc,and_comm]
  rw [h₀]
  have hi : fiber m r (heavy C N A m U) ⊆ fiber m r U := filter_subset_filter _ (filter_subset _ _)
  rcases eq_empty_or_nonempty (fiber m r (heavy C N A m U)) with he|⟨n,hn⟩
  · rw [he,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hn,hr⟩ := mem_filter.mp hn
  have ht := (mem_filter.mp hn).2
  rw [hr] at ht
  exact (Nat.cast_le.mpr (card_le_card hi)).trans ht

theorem tail {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ((biased N m U).card:ℝ) ≤ constant C * scale N := by
  filter_upwards [BalanceTail.tail hc,DeficitClean.size hc,BalanceLevels.eventually_ready]
    with N hh he h
  intro D A hs ht U hU m hm
  have h₁ := hh D A hs ht U hU m hm
  have h₂ : debris C N A U ≤ 5 * SliceTail.err N :=
    (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (he D A hs ht)
  have h₃ := (debit hm.1 C A U).trans (mul_le_mul_of_nonneg_left h₂ (log_natCast_nonneg _))
  have h₄ := (DeficitRate.scales h.hl h.hll).2.1
  have h₅ := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (splitRows h.hl C A m U)).trans
    (card_union_le _ _))
  rw [Nat.cast_add] at h₅
  unfold constant
  linarith only [h₁,h₃,h₄,h₅]

theorem global {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
    constant C * scale N < U.card → distance N 1 U < 2 * threshold N := by
  filter_upwards [tail hc,ProfileSquares.asymptotics,ClassParameters.levels] with N hh h hv
  intro D A hs ht U hU hu
  have hm : permitted N 1 := ⟨le_rfl,one_le_pow₀ ((one_le_pow₀ hv.1).trans hv.2.1),
    by simpa [tau] using one_le_pow₀ (n:=22) h.2.1⟩
  by_contra! he
  have h₁ : biased N 1 U = U := by
    apply filter_true_of_mem
    intro n _
    have hx : fiber 1 (n % 1) U = U := filter_true_of_mem (fun _ _ => Nat.modEq_one)
    exact hx.symm ▸ he
  exact hu.not_ge (by simpa [h₁] using hh D A hs ht U hU 1 hm)

end
end BalanceOriginal
