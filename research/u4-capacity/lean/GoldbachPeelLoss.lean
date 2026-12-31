import GoldbachPeelFixed

/-!
# The deletion bound for two-sided pruning is independent of the number of rounds
-/

namespace PeelLoss
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PeelLoop MaskCells PeelRows PairedAsymptotic CommonErrors BranchPacking

def start (C : ℝ) (N : ℕ) (S A : Finset ℕ) : State := (S,balanced (extra C) N A)

theorem pool_count {C : ℝ} {N : ℕ} {D A U : Finset ℕ} {J : Marks}
    (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hw : ((abandoned C N A).card:ℝ) ≤ 2*(N:ℝ)/(log N)^35)
    (hv : U ⊆ keep N D J)
    (hd : MaskCompare.close N (keep N D J) (keep N A J)) :
    (U.card:ℝ) ≤ (pool C N A J).card + 13 * scale N := by
  have hx : 1 ≤ ExplicitCertificates.cutoff N := by
    apply Nat.le_floor
    rw [Nat.cast_one,Real.one_le_exp_iff]
    exact div_nonneg (Real.log_natCast_nonneg N) (by norm_num)
  have h₀ := (abs_le.mp (MaskCompare.total hx hd)).2
  have h₁ : keep N A J ⊆ pool C N A J ∪ abandoned C N A := by
    intro n hn
    obtain ⟨hn,hj⟩ := mem_filter.mp hn
    by_cases h : n ∈ balanced (extra C) N A
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hj⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hn,h⟩)
  have h₂ : ((keep N A J).card:ℝ) ≤ (pool C N A J).card + ((abandoned C N A).card:ℝ) := by
    exact_mod_cast (card_le_card h₁).trans (card_union_le _ _)
  have hp := zero_lt_one.trans_le hl
  have h₃ : 2*(N:ℝ)/(log N)^35 ≤ 2*SliceTail.err N := by
    rw [SliceTail.err,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hl (by decide))
  linarith only [h₀,h₂,h₃,hw,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hv),
    SliceTail.err_le hl hll]

theorem all_rounds {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b i : ℕ,
      let X := run N b i (start C N S A)
      (S.card:ℝ) ≤ X.1.card + MaskStrong.bound C b * scale N ∧
      (S.card:ℝ) ≤ X.2.card + (MaskStrong.bound C b + 13) * scale N := by
  filter_upwards [MaskStrong.main hc,BranchPacking.supply hc,AvoidScale.subset,
    CommonErrors.omitted hc,ProfileSquares.asymptotics] with N hm hv hp hw h
  intro D A hs ht S hS b i X
  have hF := MarkedUniform.scale_nonneg N
  rcases le_or_gt (S.card:ℝ) (MaskStrong.bound C b * scale N) with hsmall|hbig
  · constructor
    · exact hsmall.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith only [hsmall,hF,Nat.cast_nonneg (α:=ℝ) X.2.card]
  obtain ⟨V,f,hv⟩ := hv D A hs ht
  obtain ⟨U,hU,J,hj,he⟩ := hm D A hs ht V f hv S hS b hbig
  have h₀ := shelter hp hj
  have h₁ : U ⊆ X.1 ∧ pool C N A J ⊆ X.2 :=
    persists (Y:=start C N S A) hU (filter_subset _ _) h₀ i
  obtain ⟨_,_,_,_,ha,_,hd,_⟩ := hj.1
  have h₂ := pool_count h.2.1 h.2.2.1 (hw D A hs ht) ha.1 hd
  refine ⟨he.trans (add_le_add (Nat.cast_le.mpr (card_le_card h₁.1)) le_rfl),?_⟩
  linarith only [he,h₂,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h₁.2)]

end
end PeelLoss
