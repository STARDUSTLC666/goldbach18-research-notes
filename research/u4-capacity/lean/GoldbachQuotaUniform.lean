import GoldbachQuotaGain

/-!
# A uniform saving of four log two times N over log squared versus the baseline
-/

namespace QuotaUniform
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow QuotaTriangle QuotaWindow QuotaStrip QuotaPrime QuotaGain TileSize TileBlock TilePrimes TilePartition

theorem line : ContinuousAt saving 1 := by
  unfold saving bonus QuotaGain.slope coeff lowerSum expense
  fun_prop (disch := norm_num)

theorem at_one : saving 1 = 4 * log 2 := by
  unfold saving bonus QuotaGain.slope coeff lowerSum expense
  norm_num

theorem trimmed {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
      (D.card:ℝ) ≤ revised C N := by
  filter_upwards [ready (C+1),widening hc] with N hr hw
  intro D A hs ht
  rw [hs.2.2.1]
  exact QuotaWindow.upper hr hw hs ht (Subset.refl _)

theorem save {C a : ℝ} (hc : 0 ≤ C) (ha : a < 4*log 2) :
    ∀ᶠ N : ℕ in atTop, revised C N + a * J N ≤ old C N := by
  obtain ⟨b,hb,hh⟩ := narrow (b:=-a) (f:=fun t => -saving t) line.neg
    (by rw [at_one];exact neg_lt_neg ha)
  filter_upwards [improve hc hb,ProfileSquares.asymptotics] with N h hn
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (neg_lt_neg_iff.mp hh).le
    (positive hn.1 hn.2.1).le)).trans h

theorem tables {C a : ℝ} (hc : 0 ≤ C) (ha : a < 32*width C*log 2) (ha' : 0 ≤ a) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ g T, Tiling (rows C N) (depth N) g A T →
      (T.card:ℝ) + a*(FanVolume.W N/log (log N)) ≤ old C N / volume C N := by
  have hw := FanVolume.width_pos hc
  obtain ⟨b,hb,h⟩ := narrow (b:=4*log 2) (f:=fun t => a*t/(8*width C))
    (by fun_prop) (by rw [mul_one,div_lt_iff₀ (by positivity)];linarith only [ha])
  filter_upwards [trimmed hc,save hc h,FanVolume.rounded hc hb,ProfileSquares.asymptotics]
    with N ht hs hr hn
  intro D A hD hA g T hT
  obtain ⟨hu,hW,hv⟩ := FanVolume.identity hc hn.1 hn.2.1 hn.2.2.1
  have hm : 0 < (volume C N:ℝ) := pos_of_mul_pos_right (hu.trans_le hr.1)
    (zero_lt_one.trans hb.1).le
  have he := zero_lt_one.trans_le hn.2.2.1
  have hh := QuotaDirect.tiling (C:=C) hD (ht D A hD (pass hA)) g T hT
  rw [le_div_iff₀ hm,add_mul]
  refine (add_le_add hh ?_).trans hs
  refine (mul_le_mul_of_nonneg_left hr.2 (by positivity :
    0 ≤ a*(FanVolume.W N/log (log N)))).trans_eq ?_
  change 8*width C*FanVolume.W N*FanVolume.unit C N = log (log N) * J N at hv
  have hj : J N = 8*width C*FanVolume.W N*FanVolume.unit C N/log (log N) :=
    (eq_div_iff he.ne').mpr ((mul_comm _ _).trans hv.symm)
  rw [hj]
  field_simp

end
end QuotaUniform
