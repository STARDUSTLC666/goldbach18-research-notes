import GoldbachQuotaScore

/-!
# A table bound obtained from residue histograms, without finding any support grids
-/

namespace QuotaDirect
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale QuotaRows QuotaMirror QuotaScore

def budget (C : ℝ) (N : ℕ) (D S : Finset ℕ) (I : Finset Move)
    (μ : Move → ℝ) (τ : ℕ → ℝ) : ℝ :=
  684 * FanScreen.loss N + (∑ d ∈ D, total N D I μ d) + amount I μ * (2*drift C N) +
    score C N S (rest N D I μ) τ

def Direct (C : ℝ) (N : ℕ) : Prop :=
  ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ w Z, FanVote.weights N w → cheap N D Z →
    ∀ I ⊆ moduli N ×ˢ moduli N, ∀ μ : Move → ℝ, (∀ i ∈ I, 0 ≤ μ i) →
    ∀ τ : ℕ → ℝ, (∀ p, 0 ≤ τ p) →
    let S := eligible C N D w Z
    let b := budget C N D S I μ τ
    (D.card:ℝ) ≤ b ∧
    (∀ g T, Tiling (rows C N) (depth N) g A T → (T.card:ℝ)*volume C N ≤ b) ∧
    b ≤ 684 * FanScreen.loss N + amount I μ * (base N + 2*drift C N) +
      score C N S (rest N D I μ) τ

theorem tiling {C : ℝ} {N : ℕ} {A D : Finset ℕ} {b : ℝ}
    (hs : Shape N D A) (h : (D.card:ℝ) ≤ b) :
    ∀ g T, Tiling (rows C N) (depth N) g A T → (T.card:ℝ)*volume C N ≤ b := by
  intro g T ht
  rw [← Nat.cast_mul,← TileVolume.count ht]
  rw [hs.2.2.1] at h
  exact (Nat.cast_le.mpr (card_le_card ht.sub)).trans h

theorem direct {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Direct C N := by
  filter_upwards [FanScreen.outside hc,ProfileSquares.asymptotics] with N ho hn
  intro D A hs ht w Z hw hz I hi μ hμ τ hτ S b
  have hb := base_nonneg hn.2.1
  have hh : (D.card:ℝ) ≤ b := by
    have hu : A ∩ S ⊆ A := inter_subset_left
    have hv : A ∩ S ⊆ S := inter_subset_right
    have he := QuotaScore.upper hs ht hu hv (rest_nonneg N D I μ) (rest_le hb hμ D) hτ
    exact (prebound hc hn.2.1 hb hs ht hi hμ S).trans
      (add_le_add (add_le_add (add_le_add (ho D A hs ht w Z hw hz) le_rfl) le_rfl) he)
  refine ⟨hh,tiling hs hh,?_⟩
  unfold b budget
  rw [mul_add (amount I μ) (base N)]
  linarith only [QuotaFlow.deleted hb hi hμ D]

def Criterion : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ w Z, FanVote.weights N w ∧ cheap N D Z ∧
      ∃ I ⊆ moduli N ×ˢ moduli N, ∃ μ : Move → ℝ, (∀ i ∈ I, 0 ≤ μ i) ∧
        ∃ τ : ℕ → ℝ, (∀ p, 0 ≤ τ p) ∧
          budget C N D (eligible C N D w Z) I μ τ ≤ B * scale N

theorem sufficient (h : Criterion) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hh⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hh,direct hc] with N hp hd
  intro hn D A hs ht
  obtain ⟨w,Z,hw,hz,I,hi,μ,hμ,τ,hτ,hb⟩ := hp hn D A hs ht
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    ((hd _ _ hs ht w Z hw hz I hi μ hμ τ hτ).1.trans hb)

end
end QuotaDirect
