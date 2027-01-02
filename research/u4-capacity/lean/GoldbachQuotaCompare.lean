import GoldbachQuotaDirect

/-!
# Relate the cheap score to the full repeated test, uniformly in the colouring
-/

namespace QuotaCompare
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale QuotaRows QuotaMirror QuotaScore QuotaDirect

variable {C : ℝ} {N k : ℕ} {U D A S : Finset ℕ} {tag : ℕ → ℕ} {r : ℕ → ℝ}
  {I : Finset Move} {μ : Move → ℝ}

theorem tracks (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (ht : palette N tag S)
    (hn : 0 < N) (hl : 1 ≤ log (log N)) (hb : 0 < base N)
    (hx : ∀ x ∈ S, x < N) (hd : ∀ d ∈ D, d < N)
    (hi : I ⊆ moduli N ×ˢ moduli N) (hw : ∀ i ∈ I, 0 ≤ μ i) (hr : ∀ p, 0 ≤ r p) :
    let R := keep C N k S D tag I μ
    (∑ x ∈ S \ R, rest N D I μ x) ≤ amount I μ * overhead N ∧
    QuotaDirect.budget C N D S I μ r ≤ QuotaDirect.budget C N D R I μ r + amount I μ * overhead N ∧
    (∑ x ∈ S, rest N D I μ x) ≤ (R.card:ℝ) + amount I μ * overhead N := by
  intro R
  have hh := leftover hg hk hs (Subset.refl _) ht hn hl hb hx hd hi hw
  have hR : R ⊆ S := filter_subset _ _
  have he := QuotaScore.restrict C N hR (rest_nonneg N D I μ) hr
  have hl' := he.trans (add_le_add le_rfl hh)
  refine ⟨hh,?_,?_⟩
  · unfold QuotaDirect.budget
    rw [add_assoc _ (score C N R _ _)]
    exact add_le_add le_rfl hl'
  rw [QuotaTrack.partition _ R,inter_eq_right.mpr hR,add_comm]
  refine add_le_add ?_ hh
  have h := sum_le_sum (s:=R) (fun x _ => rest_le hb.le hw D x)
  rwa [sum_const,nsmul_eq_mul,mul_one] at h

theorem filtered (hg : ready C N) (hk : enough C N k)
    (hc : 0 ≤ C) (hn : 0 < N) (hl : 1 ≤ log N) (he : 1 ≤ log (log N)) (hb : 0 < base N)
    (hs : Shape N D A) (ht : Tests C N D A)
    (hu : S ⊆ catalog C N) (ho : ((A \ S).card:ℝ) ≤ 684*FanScreen.loss N)
    (hm : palette N tag A) (hi : I ⊆ moduli N ×ˢ moduli N) (hw : ∀ i ∈ I, 0 ≤ μ i)
    (hr : ∀ p, 0 ≤ r p) :
    (D.card:ℝ) ≤ QuotaDirect.budget C N D (keep C N k S D tag I μ) I μ r +
      amount I μ * overhead N := by
  let R := keep C N k S D tag I μ
  let V := A ∩ S
  have ha : V ⊆ A := inter_subset_left
  have hx : palette N tag V :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image ha))).trans hm
  have hh := leftover hg hk hu (show V ⊆ S from inter_subset_right) hx hn he hb
    (fun x hv => (hs.2.1 _ (ha hv)).2.1) (fun d hd => (hs.1 _ hd).2) hi hw
  have h₁ := QuotaScore.upper hs ht
    (show V ∩ R ⊆ A from inter_subset_left.trans ha) inter_subset_right
    (rest_nonneg N D I μ) (rest_le hb.le hw D) hr
  have h₂ := prebound hc hl hb.le hs ht hi hw S
  rw [QuotaTrack.partition (A ∩ S) R] at h₂
  unfold QuotaDirect.budget
  linarith only [h₂,h₁,hh,ho]

end
end QuotaCompare
