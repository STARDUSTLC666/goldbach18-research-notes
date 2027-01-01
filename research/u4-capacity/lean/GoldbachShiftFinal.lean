import GoldbachShiftScreen

/-!
# A simultaneous test for every prescribed family of modulus pairs
-/

namespace ShiftFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftLinks ShiftAnchor ShiftCount RootLengths FanBudget FanScreen TileSupply MaskCapacity ShiftAxis ShiftDecay RootPacking ShiftScreen ShiftResult

def Upper (c C : ℝ) (N : ℕ) : Prop :=
  ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ w Z, FanVote.weights N w → cheap N D Z →
    ∀ tag, palette N tag A → ∀ I ⊆ moduli N ×ˢ moduli N,
    let R := screen C N (order c N) (eligible C N D w Z) D tag I
    (D.card:ℝ) ≤ R.card + (684*FanScreen.loss N + I.card*(15*base N)) ∧
      ((I.card:ℝ) ≤ log (log N) → (D.card:ℝ) ≤ R.card + 699*scale N)

def Combined : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → ∀ᶠ N : ℕ in atTop, Complete c C N ∧ Upper c C N

theorem conclusion (h : ShiftIndependent.Power) : Combined := by
  obtain ⟨c,B,hc,input⟩ := h
  refine ⟨c,hc,?_⟩
  intro C hC
  filter_upwards [ShiftResult.at_one hC hc input,ShiftGeometry.geometry hC,
    ProfileSquares.asymptotics,ShiftPlenty.toll,RootPacking.simultaneous hC,
    FanScreen.outside hC,ShiftDecay.budget hC hc (le_max_right B 0),
    ShiftLinks.threshold] with N hd hg hn ht hp ho hb hl
  have ha : abundant C N (order c N) := by
    refine ⟨fun U hu => ?_,hl⟩
    refine (ShiftAxis.loss (c:=c) (B:=max B 0) hu rfl ?_ _).trans hb
    intro S hs hf
    exact (input _ (Nat.succ_pos _) S hs hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨hd,?_⟩
  intro D A hs hh w Z hw hz tag hm I hi R
  obtain ⟨P,hP⟩ := hp D A hs hh
  have hr : (D.card:ℝ) ≤ R.card + (684*FanScreen.loss N + I.card*(15*base N)) := by
    rw [hs.2.2.1]
    apply ShiftScreen.combine (ho D A hs hh w Z hw hz)
    intro z hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hi hx)
    exact single hg ha hn.1 ht hs hP (filter_subset _ _) inter_subset_right
      inter_subset_left hm h₁ h₂
  refine ⟨hr,fun he => ?_⟩
  have h₁ : base N ≤ scale N := by
    rw [← base_scale]
    exact le_mul_of_one_le_left (base_nonneg hn.2.1) hn.2.2.1
  have h₂ : FanScreen.loss N ≤ base N := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hn.2.2.1) (by have := hn.2.1;positivity)
  have h₃ := (mul_le_mul_of_nonneg_right he (base_nonneg hn.2.1)).trans_eq (base_scale N)
  linarith only [hr,h₁,h₂,h₃]

end
end ShiftFinal
