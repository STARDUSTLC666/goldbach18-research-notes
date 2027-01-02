import GoldbachCensusReserve
import GoldbachCensusAsymptotic

/-!
# Embedding the additions of any principal swap, up to a controlled loss
-/

namespace CensusExtend
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusSelect CensusScale CensusScreen CensusBulk CensusLimited CensusAvoid
  CensusPairs CensusReserve FanFactor FanScale

variable {C : ℝ} {N : ℕ} {A D U : Finset ℕ}

theorem overlap (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A ⊆ columns N,
      (roomIn C N A:ℝ) ≤ roomIn C N (A ∩ usable C N) + penalty C * scale N := by
  filter_upwards [CensusScale.threshold hc,CensusScale.tiny_loss hc,
    CensusAvoid.cost hc,PrismScale.ready hc] with N hz ht hb hn
  intro he A ha
  let Y := A.filter fun x => x.minFac ∉ tiny C N
  have hY : Y ⊆ columns N := (filter_subset _ _).trans ha
  have hB : ((both C N).card:ℝ) ≤ 576*PrismScale.tail N := by
    refine le_trans ?_ (active_loss hc hn.nat hn.log1 hz.2.2.1)
    have hv := card_image_le (s:=active C N ×ˢ active C N)
      (f:=fun z : ℕ × ℕ => z.1*z.2)
    rw [card_product] at hv
    rw [sq,both]
    exact_mod_cast hv
  have hi : (Y \ both C N) \ blocked C N ⊆ A ∩ usable C N := by
    intro x hx
    obtain ⟨hx,hu⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hv⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hw⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨hx,mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha hx,hw⟩,hv⟩,hu⟩⟩
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (discard C N A (tiny C N))
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (CensusRows.remove (C:=C) hY (both C N))
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr (CensusRows.remove (C:=C)
    (show Y \ both C N ⊆ columns N from sdiff_subset.trans hY) (blocked C N))
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (CensusSelect.monotone C N hi)
  rw [Nat.cast_add,Nat.cast_mul] at h₁
  rw [Nat.cast_add] at h₂ h₃
  change _ ≤ (roomIn C N Y:ℝ) + _ at h₁
  unfold penalty
  linarith only [h₁,h₂,h₃,h₄,ht,hB,hb he,hn.cancel.2,hn.signs.1]

theorem loss (hs : Shape N D A) (ht : Pass C N D A) :
    A.card ≤ roomIn C N A + (factors N).card := by
  rw [← maps (CensusRows.subset hs),roomIn,show (factors N).card = ∑ _p ∈ factors N, (1:ℕ) by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hh := ceiling hs ht hp
  omega

theorem factors_bound :
    ∀ᶠ N : ℕ in atTop, ((factors N).card:ℝ) ≤ scale N := by
  filter_upwards [RareCut.slow 3 1,ProfileSquares.asymptotics] with N h hn
  rw [one_mul] at h
  have he : (factors N).card ≤ ⌊sqrt N⌋₊ := by
    have hi : factors N ⊆ Ioc (0:ℕ) ⌊sqrt N⌋₊ := by
      intro p hp
      obtain ⟨hv,hpr⟩ := Nat.mem_primesLE.mp hp
      exact mem_Ioc.mpr ⟨hpr.pos,hv⟩
    simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hi
  have hs := (Nat.cast_le (α:=ℝ) |>.mpr he).trans (Nat.floor_le (sqrt_nonneg N))
  have hl := zero_lt_one.trans_le hn.2.1
  rw [scale,le_div_iff₀ (by positivity)]
  exact ((mul_le_mul hs h (by positivity) (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (Nat.cast_nonneg _))).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hn.2.2.1))

theorem keep (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, Shape N D A → Pass C N D A →
      ∃ U, reserve C N U ∧ ((A \ U).card:ℝ) ≤ (penalty C+1)*scale N := by
  filter_upwards [CensusReserve.supply hc,overlap hc,factors_bound] with N hs hb hf
  intro he D A h ht
  have hu : usable C N ⊆ columns N := sdiff_subset.trans (CensusBulk.sub C N)
  have h₀ : bounded C N ∅ := by intro p _;simp [row]
  obtain ⟨X,_,hx,hx',heq⟩ := CensusSelect.choose
    (show A ∩ usable C N ⊆ columns N from inter_subset_right.trans hu) (empty_subset _) h₀
  obtain ⟨V,hv,hw⟩ := hs he X (hx.trans inter_subset_right) hx'
  have h₁ := hb he A (CensusRows.subset h)
  have h₂ := loss h ht
  have h₃ := card_sdiff_add_card_inter A V
  have h₄ := (card_le_card (show X ⊆ A ∩ V from subset_inter (hx.trans inter_subset_left) hv))
  have hi : (A \ V).card + roomIn C N (A ∩ usable C N) ≤ roomIn C N A + (factors N).card := by omega
  have hj := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_add,Nat.cast_add] at hj
  exact ⟨V,hw,by linarith only [hj,h₁,hf]⟩

end
end CensusExtend
