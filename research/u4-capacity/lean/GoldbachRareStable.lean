import GoldbachRareShift

/-!
# Uniform stability of ordered representation counts for each admissible swap
-/

namespace RareStable
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareShift RareSurvivors ClassParameters FreeMain MaskCapacity

def post (N y : ℕ) (D A : Finset ℕ) :=
  let S := (original N \ D) ∪ A
  S.filter fun x => y-x ∈ S

theorem gain {N y : ℕ} {D A : Finset ℕ} (hs : Shape N D A) :
    (post N y D A).card ≤ (kept D y).card + 2 * (touched N y A A).card := by
  let T := touched N y A A
  let Q := T.image fun x => y-x
  have hi : post N y D A ⊆ kept D y ∪ (T ∪ Q) := by
    intro x hx
    obtain ⟨hx,hq⟩ := mem_filter.mp hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨hp,hx'⟩ := mem_sdiff.mp h
      obtain ⟨_,hp⟩ := mem_filter.mp hp
      rcases mem_union.mp hq with h'|h'
      · obtain ⟨hq',hq''⟩ := mem_sdiff.mp h'
        have hpr := (mem_filter.mp hq').2
        have hv := hpr.pos
        exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp.one_lt,by omega⟩,hp⟩,hpr⟩,hx',hq''⟩)
      have hv := (hs.2.1 _ h').1
      have he : y-(y-x) = x := by omega
      have hr : y-x ∈ T := mem_filter.mpr ⟨h',Or.inl (by rw [he];exact hp)⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hr,he⟩))
    refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,?_⟩))
    rcases mem_union.mp hq with h'|h'
    · exact Or.inl (mem_filter.mp (mem_sdiff.mp h').1).2
    exact Or.inr (Or.inl h')
  have he := (card_le_card hi).trans (card_union_le _ _)
  have hm := card_union_le T Q
  have hh : Q.card ≤ T.card := card_image_le
  change _ ≤ _ + 2 * T.card
  omega

theorem stable {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ y : ℕ, 1 ≤ y → Even y →
        ((representations y).card:ℝ) ≤ (kept D y).card + 2 * expense C N y ∧
        ((post N y D A).card:ℝ) ≤ (kept D y).card + 2 * expense C N y ∧
        (y ≤ N → |((post N y D A).card:ℝ) - (representations y).card| ≤ 2 * expense C N y) := by
  filter_upwards [estimate hc] with N h
  intro D A hs ht y hy he
  have hl : RareLoss.lost D y ⊆ touched N y A D := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,Or.inl (mem_filter.mp hx).2⟩
  have ha := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hl)).trans
    (h D A hs ht D (Or.inl (Subset.refl _)) _ hy he)
  have hb := h D A hs ht A (Or.inr (Subset.refl _)) _ hy he
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr (RareSurvivors.cost D y)
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (gain (y:=y) hs)
  push_cast at hc' hd
  refine ⟨by linarith only [ha,hc'],by linarith only [hb,hd],?_⟩
  intro hm
  have h₁ : kept D y ⊆ post N y D A := by
    intro x hx
    obtain ⟨hp,hq,_⟩ := contains (A:=A) hm hx
    exact mem_filter.mpr ⟨hp,hq⟩
  have h₂ : kept D y ⊆ representations y := filter_subset _ _
  exact abs_le.mpr ⟨by linarith only [ha,hc',Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h₁)],
    by linarith only [hb,hd,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h₂)]⟩

def limit (C : ℝ) := 40 * coeff C + 21

theorem uniform {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y ≤ N → expense C N y ≤ limit C * scale N := by
  filter_upwards [FreeThreshold.totient_uniform,BalanceLevels.eventually_ready] with N h hn
  intro y hy hy'
  have h₁ := ClassParameters.totient hy
  have hp : 0 < (y:ℝ) := Nat.cast_pos.mpr hy
  have hφ : 0 < (y.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hy)
  rw [← one_div,div_eq_div_iff hp.ne' hφ.ne',one_mul] at h₁
  have hv : P y ≤ 40 * log (log N) := by
    apply le_of_mul_le_mul_right _ hφ
    rw [h₁]
    exact h y hy hy'
  have h₂ := mul_le_mul_of_nonneg_left hv (mul_nonneg (coeff_pos hc).le (base_nonneg hn.hl))
  have h₃ := (le_mul_of_one_le_left (show 0 ≤ SliceTail.err N by
    have := Real.log_natCast_nonneg N
    unfold SliceTail.err
    positivity) hn.hl).trans (DeficitRate.scales hn.hl hn.hll).2.1
  unfold expense limit
  rw [add_mul]
  refine add_le_add (h₂.trans_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by norm_num))
  rw [← base_scale]
  ring

end
end RareStable
