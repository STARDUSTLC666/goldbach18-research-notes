import GoldbachProductHits

/-!
# Transferring entire unions of occupied rows through the common mask
-/

namespace ProductMove
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductHits PeelRows MaskCompare MaskCells ExplicitCertificates CommonErrors

theorem unrestricted {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ J : Marks, |((keep N D J).card:ℝ) - (keep N A J).card| ≤ 11*SliceTail.err N := by
  filter_upwards [MaskCompare.moves hc,ProductHits.dense]
    with N h hw
  intro D A hs ht J
  rcases le_or_gt (cost N J) (5 * log (log N)) with hμ|hμ
  · have hx : 1 ≤ cutoff N := by
      apply Nat.le_floor
      rw [Nat.cast_one,Real.one_le_exp_iff]
      exact div_nonneg (Real.log_natCast_nonneg N) (by norm_num)
    exact total hx (h D A hs ht J hμ)
  have hd := hw J hμ D (fun n hn => mem_range.mpr (hs.1 n hn).2)
  have ha := hw J hμ A (fun n hn => mem_range.mpr (hs.2.1 n hn).2.1)
  have hd₀ := Nat.cast_nonneg (α:=ℝ) (keep N D J).card
  have ha₀ := Nat.cast_nonneg (α:=ℝ) (keep N A J).card
  rw [abs_le]
  constructor <;> linarith only [hd,ha,hd₀,ha₀]

theorem move {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ J K : Marks, ∀ U ⊆ keep N D J, ∀ T, pool C N A J ⊆ T →
    ((hits N U K).card:ℝ) ≤ (hits N T K).card + 24*SliceTail.err N := by
  filter_upwards [unrestricted hc,CommonErrors.omitted hc,ProfileSquares.asymptotics] with N h hw hN
  intro D A hs ht J K U hU T hT
  have hl := hN.2.1
  have := zero_lt_one.trans_le hl
  have h₀ := (abs_le.mp (h D A hs ht J)).2
  have h₁ := (abs_le.mp (h D A hs ht (J ∪ K))).1
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (mono (N:=N) hU K))
  have h₃ : hits N (keep N A J) K ⊆ hits N T K ∪ abandoned C N A := by
    intro n hn
    obtain ⟨hh,hx⟩ := hits_iff.mp hn
    obtain ⟨ha,hj⟩ := mem_filter.mp hh
    by_cases he : n ∈ balanced (extra C) N A
    · exact mem_union_left _ (hits_iff.mpr ⟨hT (mem_filter.mpr ⟨he,hj⟩),hx⟩)
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,he⟩)
  have h₄ : ((hits N (keep N A J) K).card:ℝ) ≤ (hits N T K).card +
      ((abandoned C N A).card:ℝ) := by exact_mod_cast (card_le_card h₃).trans (card_union_le _ _)
  have h₅ : ((abandoned C N A).card:ℝ) ≤ 2 * SliceTail.err N := by
    refine (hw D A hs ht).trans ?_
    rw [SliceTail.err,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide))
  linarith only [h₀,h₁,h₂,h₄,h₅,plus N D J K,plus N A J K]

end
end ProductMove
