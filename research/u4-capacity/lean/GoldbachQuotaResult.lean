import GoldbachQuotaCompare

/-!
# The two versions of the certified bound and their comparison
-/

namespace QuotaResult
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale QuotaRows QuotaMirror QuotaScore QuotaDirect QuotaCompare

def Upper (c C : ℝ) (N : ℕ) : Prop :=
  ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ w Z, FanVote.weights N w → cheap N D Z →
    ∀ tag, palette N tag A →
    ∀ I ⊆ moduli N ×ˢ moduli N, ∀ μ : Move → ℝ, (∀ i ∈ I, 0 ≤ μ i) →
    ∀ τ : ℕ → ℝ, (∀ p, 0 ≤ τ p) →
    let S := eligible C N D w Z
    let R := keep C N (order c N) S D tag I μ
    let b := QuotaDirect.budget C N D R I μ τ + amount I μ * overhead N
    (D.card:ℝ) ≤ b ∧
    (∀ g T, Tiling (rows C N) (depth N) g A T → (T.card:ℝ)*volume C N ≤ b) ∧
    b ≤ 684*FanScreen.loss N + amount I μ * (base N + margin N) +
      score C N R (rest N D I μ) τ ∧
    score C N R (rest N D I μ) τ ≤ R.card ∧
    (palette N tag S →
      QuotaDirect.budget C N D S I μ τ ≤ b ∧
      (∑ x ∈ S \ R, rest N D I μ x) ≤ amount I μ * overhead N)

def Result : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C →
    ∀ᶠ N : ℕ in atTop, Direct C N ∧ Upper c C N

theorem conclusion (h : ShiftIndependent.Power) : Result := by
  obtain ⟨c,B,hc,input⟩ := h
  refine ⟨c,hc,?_⟩
  intro C hC
  filter_upwards [QuotaDirect.direct hC,ShiftGeometry.geometry hC,
    ProfileSquares.asymptotics,FanScreen.outside hC,ShiftSavings.eventual hC hc input,
    QuotaScale.corrected hC] with N hd hg hn ho hk he
  refine ⟨hd,?_⟩
  intro D A hs ht w Z hw hz tag hm I hi μ hμ τ hτ S R b
  have hS : S ⊆ catalog C N := filter_subset _ _
  have hN := hn.1
  have hL := zero_lt_one.trans_le hn.2.1
  have hll := zero_lt_one.trans_le hn.2.2.1
  have hb : 0 < base N := by unfold base; positivity
  have h₁ : (D.card:ℝ) ≤ b :=
    filtered hg hk hC hn.1 hn.2.1 hn.2.2.1 hb hs ht hS
      (ho D A hs ht w Z hw hz) hm hi hμ hτ
  refine ⟨h₁,tiling hs h₁,?_,QuotaScore.card C N R τ
    (rest_nonneg N D I μ) (rest_le hb.le hμ D),?_⟩
  · have h₀ : 0 ≤ amount I μ := sum_nonneg hμ
    unfold b QuotaDirect.budget
    linarith only [QuotaFlow.deleted hb.le hi hμ D,mul_le_mul_of_nonneg_left he h₀]
  intro hp
  have h₂ := tracks hg hk hS hp hn.1 hn.2.2.1 hb
    (fun _ hx => (mem_filter.mp hx).2.1) (fun _ hx => (hs.1 _ hx).2) hi hμ hτ
  exact ⟨h₂.2.1,h₂.1⟩

end
end QuotaResult
