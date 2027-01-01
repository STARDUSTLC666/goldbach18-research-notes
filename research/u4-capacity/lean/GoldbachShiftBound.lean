import GoldbachShiftSavings

/-!
# Bound the table count by a repeated test depending on the deleted primes
-/

namespace ShiftBound
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftCode ShiftAnchor ShiftSlice FanBudget FanScreen TileBlock TilePartition TileSupply TileSize RootLengths RootPacking MaskCapacity ShiftPeel ShiftGeometry ShiftLocal ShiftCohort ShiftReserve ShiftCore TilePrimes

def Upper (c C : ℝ) (N : ℕ) : Prop :=
  ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ w Z, FanVote.weights N w → cheap N D Z →
    ∀ tag, palette N tag A → ∀ I ⊆ moduli N ×ˢ moduli N,
    ∀ μ : Move → ℝ, (∀ i ∈ I, 0 ≤ μ i) →
    let S := eligible C N D w Z
    let R := keep C N (order c N) S D tag I μ
    let V := keep C N (order c N) (A ∩ S) D tag I μ
    let L := 684 * FanScreen.loss N + (∑ i ∈ I, μ i) * (15*base N)
    V ⊆ R ∧ ((A \ V).card:ℝ) ≤ L ∧ (D.card:ℝ) ≤ R.card + L ∧
      ((∑ i ∈ I, μ i) ≤ log (log N) → L ≤ 699 * scale N) ∧
      ∀ g T, Tiling (rows C N) (depth N) g A T →
        (T.card:ℝ)*volume C N ≤ R.card + L

def Result : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C →
    ∀ᶠ N : ℕ in atTop, ShiftResult.Complete c C N ∧ Upper c C N

theorem conclusion (h : Power) : Result := by
  obtain ⟨c,B,hc,input⟩ := h
  refine ⟨c,hc,?_⟩
  intro C hC
  filter_upwards [ShiftResult.at_one hC hc input,ShiftGeometry.geometry hC,
    ProfileSquares.asymptotics,ShiftPlenty.toll,RootPacking.simultaneous hC,
    FanScreen.outside hC,ShiftSavings.eventual hC hc input] with N hd hg hn ht hp ho hk
  refine ⟨hd,?_⟩
  intro D A hs hh w Z hw hz tag hm I hi μ hμ S R V L
  obtain ⟨P,hP⟩ := hp D A hs hh
  have hu : A ∩ S ⊆ catalog C N := inter_subset_right.trans (filter_subset _ _)
  have hV : V ⊆ R := ShiftCore.mono hμ inter_subset_right
  have hv : ((A \ V).card:ℝ) ≤ L := by
    have he : A \ V ⊆ (A \ S) ∪ ((A ∩ S) \ V) := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      by_cases hy : x ∈ S
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨ha,hy⟩,hb⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hy⟩)
    have hr := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
    rw [Nat.cast_add] at hr
    exact hr.trans (add_le_add (ho _ _ hs hh w Z hw hz)
      (ShiftSavings.lost hg hk hn.1 ht hs hP hu inter_subset_left hm hi hμ))
  have hr : (A.card:ℝ) ≤ R.card + L := by
    have he := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card_sdiff_add_card (s:=A) (t:=V))
    rw [Nat.cast_add,add_comm] at he
    exact he.trans (add_le_add (Nat.cast_le.mpr (card_le_card hV)) hv)
  refine ⟨hV,hv,by rwa [hs.2.2.1],?_,?_⟩
  · intro he
    have h₁ : base N ≤ scale N := by
      rw [← base_scale]
      exact le_mul_of_one_le_left (base_nonneg hn.2.1) hn.2.2.1
    have h₂ : FanScreen.loss N ≤ base N := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hn.2.2.1) (by have := hn.2.1;positivity)
    have h₃ := (mul_le_mul_of_nonneg_right he (base_nonneg hn.2.1)).trans_eq (base_scale N)
    unfold L
    linarith only [h₁,h₂,h₃]
  intro g T hT
  rw [← Nat.cast_mul,← TileVolume.count hT]
  exact (Nat.cast_le.mpr (card_le_card hT.sub)).trans hr

end
end ShiftBound
