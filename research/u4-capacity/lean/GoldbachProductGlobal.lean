import GoldbachProductLimit

/-!
# The product bound on either side, with no choice of a base point
-/

namespace ProductGlobal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows ProductWeights ProductCosts ProductException ProductCount ProductLimit
  DivisorMoments

theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ T : Finset ℕ, T ⊆ D ∨ T ⊆ A → ∀ z : ℕ, 1 < z → z^2 ≤ level N →
    ∀ P R, valid P R → 2 * load P R ≤ log z → (∀ n ∈ T, avoids P R n) →
    (T.card:ℝ) ≤ 2 * factor C * volume N * density P R + allowance C * SliceTail.err N := by
  filter_upwards [without_mass hc,ProductException.size hc,ProfileSquares.asymptotics]
    with N h he hN
  intro D A hs ht T hT z hz hz' P R hv hb ha
  by_cases hsub : T ⊆ exceptional C N A
  · have h₁ := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)).trans (he D A hs ht)
    have hl := hN.2.1
    have := zero_lt_one.trans_le hl
    have h₂ : unitError N ≤ SliceTail.err N :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ hl (show 4 ≤ 5 by decide))
    have h₃ : 1 ≤ allowance C := by unfold allowance factor; linarith
    have h₄ := mul_nonneg (price_nonneg hc hl) (density_nonneg hv)
    have h₅ : 0 ≤ SliceTail.err N := by unfold SliceTail.err; positivity
    linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_right h₃ h₅]
  obtain ⟨d,hd,hg⟩ := not_subset.mp hsub
  have hd' : d < N := hT.elim (fun hi => (hs.1 d (hi hd)).2)
    (fun hi => (hs.2.1 d (hi hd)).2.1)
  have hx : 1 ≤ level N ^ 2 := one_le_pow₀ ((one_le_pow₀ hz.le).trans hz')
  have hτ : tau 1 ≤ (log N)^22 := by simpa [tau] using one_le_pow₀ (n:=22) hN.2.1
  have hh := h D A hs ht T hT d hd' hg 1 le_rfl hx hτ (fun _ _ => Nat.modEq_one)
    z hz hz' P R hv (Nat.coprime_one_left _) hb ha
  rwa [Nat.cast_one,div_one] at hh

end
end ProductGlobal
