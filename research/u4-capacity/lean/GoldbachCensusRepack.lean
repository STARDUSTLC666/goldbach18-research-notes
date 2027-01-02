import GoldbachCensusExtend

/-!
# A near-maximal principal replacement on every target admitting the full tests
-/

namespace CensusRepack
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusSelect CensusScale CensusScreen CensusBulk CensusLimited CensusAvoid
  CensusPairs CensusReserve FanFactor FanScale

def closeTo (C : ℝ) (N : ℕ) (X U : Finset ℕ) :=
  ((X \ U).card:ℝ) ≤ (penalty C+1)*scale N

variable {C B : ℝ} {N : ℕ} {D A U : Finset ℕ}

theorem large_reserve (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ U, reserve C N U → B*scale N ≤ U.card := by
  filter_upwards [CensusAsymptotic.lower hc (by linarith : 1 < 4*(C+1)),
    FanSupply.errors,ProfileSquares.asymptotics,logs.eventually (eventually_ge_atTop (B+penalty C))] with N h hn hw hl
  intro U hu
  have hv := hu.2.2.2
  change B+penalty C ≤ log (log N) at hl
  have ht : (B+penalty C)*scale N ≤ V N := by
    have hs : 0 ≤ scale N := by unfold scale;have := Real.log_natCast_nonneg N;positivity
    have hh := mul_le_mul_of_nonneg_right hl hs
    exact hh.trans (mul_le_mul_of_nonneg_left hn.2.2 (zero_le_one.trans hw.2.2.1))
  linarith only [h,hv,ht]

theorem keep_cover (hd : covers N D) {D' : Finset ℕ}
    (hs : D ∩ representations N ⊆ D') (ht : D' ⊆ D) : covers N D' := by
  refine ⟨ht.trans hd.1,?_⟩
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  have hp : x ∈ representations N := mem_filter.mpr
    ⟨hx,by rw [show N-x=y by omega];exact (mem_filter.mp hy).2⟩
  have hq : y ∈ representations N := mem_filter.mpr
    ⟨hy,by rw [show N-y=x by omega];exact (mem_filter.mp hx).2⟩
  exact hd.2 _ (mem_sdiff.mpr ⟨hx,fun h => hx' (hs (mem_inter.mpr ⟨h,hp⟩))⟩)
    _ (mem_sdiff.mpr ⟨hy,fun h => hy' (hs (mem_inter.mpr ⟨h,hq⟩))⟩) he

theorem resize (hs : covers N D) {k : ℕ} (hl : (representations N).card ≤ k)
    (hh : k ≤ (original N).card) :
    ∃ D', covers N D' ∧ D'.card = k ∧ (D ⊆ D' ∨ D' ⊆ D) ∧
      (D \ D').card + k ≤ max D.card k := by
  rcases le_total D.card k with hm|hm
  · obtain ⟨D',h₁,h₂,he⟩ := exists_subsuperset_card_eq hs.1 hm hh
    refine ⟨D',⟨h₂,?_⟩,he,Or.inl h₁,?_⟩
    · have hv := sdiff_subset_sdiff (Subset.refl (original N)) h₁
      exact fun x hx y hy => hs.2 x (hv hx) y (hv hy)
    rw [sdiff_eq_empty_iff_subset.mpr h₁,card_empty,zero_add]
    exact le_max_right _ _
  have hx := (card_le_card (show D ∩ representations N ⊆ representations N from
    inter_subset_right)).trans hl
  obtain ⟨D',h₁,h₂,he⟩ := exists_subsuperset_card_eq inter_subset_left hx hm
  exact ⟨D',keep_cover hs h₁ h₂,he,Or.inr h₂,by
    rw [← he,card_sdiff_add_card_eq_card h₂];exact le_max_left _ _⟩

theorem extension (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A, Shape N D A → Tests C N D A →
      ∃ D' U, Shape N D' U ∧ Principal C N D' U ∧ reserve C N U ∧
        (D ⊆ D' ∨ D' ⊆ D) ∧ closeTo C N D D' ∧ closeTo C N A U := by
  obtain ⟨B,_,hB⟩ := ExplicitCertificates.representation_estimate hc
  filter_upwards [hB,large_reserve hc B,CensusExtend.keep hc,CensusExtend.factors_bound,
    ProfileSquares.asymptotics] with N hr hh hv hf hn
  intro he D A hs ht
  obtain ⟨U,hu,ha⟩ := hv he D A hs (pass ht)
  have hk := Nat.cast_le (α:=ℝ) |>.mp ((hr he D A hs ht).trans (hh U hu))
  obtain ⟨D',hd,he',hsub,hk'⟩ := resize (covers_of hs) hk hu.2.2.1
  obtain ⟨hw,hp⟩ := test hc hn.2.1 hu hd (Subset.refl _) he'
  refine ⟨D',U,hw,hp,hu,hsub,?_,ha⟩
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr (CensusRows.cardinal hs (pass ht))
  have ho := Nat.cast_le (α:=ℝ) |>.mpr hk'
  rw [Nat.cast_add] at hc'
  rw [Nat.cast_add,Nat.cast_max] at ho
  have hpos : 0 ≤ penalty C * scale N := by
    have := hn.2.1
    unfold penalty FreeMain.coeff scale
    positivity
  unfold closeTo
  rcases le_total (D.card:ℝ) U.card with h|h
  · rw [max_eq_right h] at ho
    have := hn.2.1
    have hp' : 0 ≤ scale N := by unfold scale;positivity
    linarith only [ho,hpos,hp']
  rw [max_eq_left h] at ho
  linarith only [ho,hc',hu.2.2.2,hf]

end
end CensusRepack
