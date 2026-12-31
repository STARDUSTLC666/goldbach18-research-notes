import GoldbachRareSparse

/-!
# Few admissible targets, even allowing a different pair of sets at every target
-/

namespace RareCount
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RarePowers RareMean RareSparse

def possible (C : ℝ) (X : ℕ) := (Ioc 0 X).filter (PairFrequency.admissible C)

theorem sum_bound {X : ℕ} {k : ℕ} {a b : ℝ} (h : 2 ≤ log X)
    (ha : a ≤ X/(log X)^(k+1)) (hb : b ≤ X/(log X)^(k+1)) :
    a + b ≤ X/(log X)^k := by
  have hp : 0 < log X := by linarith
  have h₀ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ X/(log X)^(k+1))
  have he : log X * (X/(log X)^(k+1)) = X/(log X)^k := by
    rw [pow_succ]
    field_simp
  linarith only [h₀,he,ha,hb]

theorem bound {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((possible C X).card:ℝ) ≤ X/(log X)^k := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp (RareCut.restriction hc)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [RareCut.slow (k+1) M,all_exponents (k+1),eventually_ge_atTop 1,
    hlog.eventually (eventually_ge_atTop 2)] with X h₁ h₂ h₃ h₄
  have hl : 2 ≤ log X := h₄
  have hp : 0 < log X := by linarith
  have hi : possible C X ⊆ range M ∪ targets X := by
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    rcases lt_or_ge n M with he|he
    · exact mem_union_left _ (mem_range.mpr he)
    exact mem_union_right _ (mem_filter.mpr ⟨hn,hm n he h⟩)
  have hf := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans (card_union_le _ _))
  rw [Nat.cast_add,card_range] at hf
  exact hf.trans (sum_bound hl ((le_div_iff₀ (by positivity)).mpr (h₁.trans
    (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast h₃))))) h₂)

theorem density_zero {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    Tendsto (fun X : ℕ => ((possible C X).card:ℝ) * (log X)^k / X) atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun X : ℕ => 1 / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero' (Eventually.of_forall fun X => ?_) ?_ ht
  · have := Real.log_natCast_nonneg X
    positivity
  filter_upwards [bound hc (k+1),eventually_gt_atTop 1] with X h hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (pow_nonneg hl.le k)) hp.le).trans_eq ?_
  rw [pow_succ]
  field_simp

end
end RareCount
