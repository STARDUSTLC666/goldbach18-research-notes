import GoldbachShiftCore

/-!
# A single weighted bound for the entire repeated sieve
-/

namespace ShiftSavings
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftCode ShiftAnchor ShiftSlice FanBudget FanScreen TileBlock TilePartition TileSupply TileSize RootLengths RootPacking MaskCapacity ShiftPeel ShiftGeometry ShiftLocal ShiftCohort ShiftReserve ShiftCore

variable {C : ℝ} {N k : ℕ} {D A U : Finset ℕ} {tag : ℕ → ℕ}
  {I : Finset Move} {w : Move → ℝ}

theorem lost (hg : ready C N) (hk : enough C N k) (hn : 0 < N)
    (ht : error N ≤ base N ∧ 2*sqrt N ≤ base N)
    (hs : Shape N D A) {P : TileCommon.Family} (hr : packed C N D A P)
    (hu : U ⊆ catalog C N) (ha : U ⊆ A) (hm : palette N tag A)
    (hi : I ⊆ moduli N ×ˢ moduli N) (hw : ∀ i ∈ I, 0 ≤ w i) :
    ((U \ keep C N k U D tag I w).card:ℝ) ≤ (∑ i ∈ I, w i) * (15*base N) := by
  let W := U \ keep C N k U D tag I w
  have hh : W ⊆ U := sdiff_subset
  have he : ∀ V ⊆ W, V.Nonempty → ∃ x ∈ V, 1 ≤ debit C N k U D tag I w x V := by
    intro V hv hn'
    by_contra! h
    obtain ⟨x,hx⟩ := hn'
    exact (mem_sdiff.mp (hv hx)).2 (greatest hw (Subset.refl _) (hv.trans hh) h hx)
  obtain ⟨H,ho,hH⟩ := schedule (fun x V => 1 ≤ debit C N k U D tag I w x V) W he
  have hb := sum_le_sum hH
  rw [sum_const,nsmul_eq_mul,mul_one] at hb
  refine hb.trans ?_
  unfold debit
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i h
  obtain ⟨hp,hq⟩ := mem_product.mp (hi h)
  have hl := ShiftLedger.single hg hk hn ht hs hr hu hh (hh.trans ha) hm ho hp hq
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hl (hw i h)

theorem eventual {B c : ℝ} (hc : 0 ≤ C) (h : 0 < c)
    (input : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ range n →
      free S → (S.card:ℝ) ≤ B*(n:ℝ)^(1-c)) :
    ∀ᶠ N : ℕ in atTop, enough C N (order c N) := by
  filter_upwards [ShiftDecay.budget hc h (le_max_right B 0),
    ShiftLinks.threshold,ShiftLocal.threshold] with N hb hl ht
  let n := bound C N
  have hp : ∀ S : Finset ℕ, S ⊆ range n → free S → (S.card:ℝ) ≤ max B 0*(n:ℝ)^(1-c) := by
    intro S hs hf
    exact (input n (Nat.succ_pos _) S hs hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine ⟨⟨fun V hv => (ShiftAxis.loss hv rfl hp _).trans hb,hl⟩,?_,ht⟩
  intro V hv H ho
  have h₁ := ShiftPeel.narrow (axes hv) hp ho (order c N)
  have h₂ := ShiftPeel.narrow (ShiftAxis.transpose (axes hv)) hp ho (order c N)
  refine (add_le_add h₁ h₂).trans (le_trans ?_ hb)
  exact le_of_eq (by ring)

end
end ShiftSavings
