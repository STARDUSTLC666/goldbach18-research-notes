import GoldbachQuotaBudget

/-!
# The repeated test removes little mass after the residue correction
-/

namespace QuotaTrack
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget

variable {C : ℝ} {N k : ℕ} {U D A S : Finset ℕ} {tag : ℕ → ℕ}
  {I : Finset Move} {μ : Move → ℝ}

theorem leftover (hg : ready C N) (hk : enough C N k)
    (hs : S ⊆ catalog C N) (hu : U ⊆ S) (ht : palette N tag U)
    (hn : 0 < N) (hl : 1 ≤ log (log N)) (hb : 0 < base N)
    (hx : ∀ x ∈ U, x < N) (hd : ∀ d ∈ D, d < N)
    (hi : I ⊆ moduli N ×ˢ moduli N) (hw : ∀ i ∈ I, 0 ≤ μ i) :
    (∑ x ∈ U \ keep C N k S D tag I μ, rest N D I μ x) ≤ amount I μ * overhead N := by
  let W := U \ keep C N k S D tag I μ
  have hh : W ⊆ U := sdiff_subset
  have he : ∀ V ⊆ W, V.Nonempty → ∃ x ∈ V, 1 ≤ debit C N k S D tag I μ x V := by
    intro V hv hn'
    by_contra! h
    obtain ⟨x,hx'⟩ := hn'
    exact (mem_sdiff.mp (hv hx')).2
      (greatest hw (Subset.refl _) (hv.trans (hh.trans hu)) h hx')
  obtain ⟨H,ho,hH⟩ := schedule (fun x V => 1 ≤ debit C N k S D tag I μ x V) W he
  exact QuotaBudget.bound hg hk hs (hh.trans hu) hh ht ho hn hl hb
    (fun _ h => hx _ (hh h)) hd hi hw hH

theorem partition (U V : Finset ℕ) (g : ℕ → ℝ) :
    ∑ x ∈ U, g x = ∑ x ∈ U \ V, g x + ∑ x ∈ U ∩ V, g x := by
  rw [← sum_union (by exact disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_inter.mp h').2 : Disjoint (U \ V) (U ∩ V))]
  congr 1
  ext; simp

theorem rest_nonneg (N : ℕ) (D : Finset ℕ) (I : Finset Move) (μ : Move → ℝ) (x : ℕ) :
    0 ≤ rest N D I μ x := le_max_left _ _

theorem rest_le (hb : 0 ≤ base N) (hw : ∀ i ∈ I, 0 ≤ μ i) (D : Finset ℕ) (x : ℕ) :
    rest N D I μ x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (QuotaFlow.nn hb hw D x))

theorem prebound (hc : 0 ≤ C) (hl : 1 ≤ log N) (hb : 0 ≤ base N)
    (hs : Shape N D A) (ht : Tests C N D A)
    (hi : I ⊆ moduli N ×ˢ moduli N) (hw : ∀ i ∈ I, 0 ≤ μ i) (S : Finset ℕ) :
    (D.card:ℝ) ≤ ((A \ S).card:ℝ) + (∑ d ∈ D, total N D I μ d) +
      amount I μ * (2*drift C N) + ∑ x ∈ A ∩ S, rest N D I μ x := by
  have h₁ : (A.card:ℝ) ≤ ∑ x ∈ A, (total N D I μ x + rest N D I μ x) := by
    have hx : (A.card:ℝ) = ∑ _x ∈ A, (1:ℝ) := by simp
    rw [hx]
    exact sum_le_sum (fun x _ => sub_le_iff_le_add'.mp
      (show 1 - total N D I μ x ≤ rest N D I μ x from le_max_right _ _))
  rw [sum_add_distrib,partition A S (rest N D I μ)] at h₁
  have h₂ := sum_le_sum (s:=A \ S) (fun x _ => rest_le hb hw D x)
  rw [sum_const,nsmul_eq_mul,mul_one] at h₂
  rw [hs.2.2.1]
  linarith only [h₁,h₂,QuotaFlow.transfer hc hl hb hs ht hi hw]

end
end QuotaTrack
