import GoldbachQuotaMatch

/-!
# Taking the smaller of the histogram and ordered prime bounds
-/

namespace QuotaFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale QuotaRows QuotaMirror QuotaScore QuotaDirect QuotaCompare QuotaWindow

theorem both {C a : ℝ} (hc : 0 ≤ C) (ha : a < 4*log 2) :
    ∀ᶠ N : ℕ in atTop,
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ w Z, FanVote.weights N w → cheap N D Z →
    ∀ I ⊆ moduli N ×ˢ moduli N, ∀ μ : Move → ℝ, (∀ i ∈ I, 0 ≤ μ i) →
    ∀ τ : ℕ → ℝ, (∀ p, 0 ≤ τ p) →
    let S := eligible C N D w Z
    let B := min (revised C N) (QuotaDirect.budget C N D S I μ τ)
    (D.card:ℝ) ≤ B ∧
    (∀ g T, Tiling (rows C N) (depth N) g A T → (T.card:ℝ)*volume C N ≤ B) ∧
    B + a * FanScale.J N ≤ old C N := by
  filter_upwards [QuotaDirect.direct hc,QuotaUniform.trimmed hc,QuotaUniform.save hc ha]
    with N h₁ h₂ h₃
  intro D A hs ht w Z hw hz I hi μ hμ τ hτ S B
  have h : (D.card:ℝ) ≤ B := le_min (h₂ D A hs (pass ht))
    (h₁ _ _ hs ht w Z hw hz I hi μ hμ τ hτ).1
  exact ⟨h,QuotaDirect.tiling hs h,(add_le_add (min_le_left _ _) le_rfl).trans h₃⟩

open TileSize TilePrimes FanPrime FanVolume FanScale

theorem rounding {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun N => FanVolume.unit C N / (volume C N:ℝ)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hb,hh⟩ := narrow (f:=fun t => a*t) (b:=1) (by fun_prop) (by simpa using ha)
    filter_upwards [rounded hc hb,ProfileSquares.asymptotics] with N hr hn
    have hu := (identity hc hn.1 hn.2.1 hn.2.2.1).1
    have hp := zero_lt_one.trans hb.1
    have hm := pos_of_mul_pos_right (hu.trans_le hr.1) hp.le
    have hl : 1/b ≤ FanVolume.unit C N / (volume C N:ℝ) := by
      rw [div_le_div_iff₀ hp hm,one_mul,mul_comm]
      exact hr.2
    exact lt_of_lt_of_le ((lt_div_iff₀ hp).mpr hh) hl
  intro a ha
  obtain ⟨b,hb,hh⟩ := narrow (f:=id) (b:=a) continuousAt_id ha
  filter_upwards [rounded hc hb,ProfileSquares.asymptotics] with N hr hn
  have hu := (identity hc hn.1 hn.2.1 hn.2.2.1).1
  have hm := pos_of_mul_pos_right (hu.trans_le hr.1) (zero_lt_one.trans hb.1).le
  exact lt_of_le_of_lt ((div_le_iff₀ hm).mpr hr.1) hh

theorem table_difference {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun N : ℕ =>
      (old C N / volume C N - revised C N / volume C N) / (W N / log (log N)))
      atTop (𝓝 (32 * width C * log 2)) := by
  have h := ((QuotaMatch.asymptotic hc).mul (rounding hc)).mul
    (tendsto_const_nhds (x:=8*width C))
  rw [show 4*log 2 * 1 * (8*width C) = 32*width C*log 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [ProfileSquares.asymptotics] with N hn
  obtain ⟨hu,hw,hv⟩ := identity hc hn.1 hn.2.1 hn.2.2.1
  have he := zero_lt_one.trans_le hn.2.2.1
  have hf := width_pos hc
  have hj : J N = 8*width C*W N*FanVolume.unit C N/log (log N) :=
    (eq_div_iff he.ne').mpr ((mul_comm _ _).trans hv.symm)
  rw [hj,← sub_div]
  by_cases h₀ : (volume C N:ℝ) = 0
  · simp [h₀]
  field_simp

end
end QuotaFinal
