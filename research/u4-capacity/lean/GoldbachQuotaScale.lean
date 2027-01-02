import GoldbachQuotaBudget

/-!
# The total excess over one unit of residue cost tends to zero
-/

namespace QuotaScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaWaste QuotaFlow QuotaPair QuotaBudget

def margin (N : ℕ) := 14*base N / log (log N)^2

theorem geometric : ∀ᶠ N : ℕ in atTop,
    overhead N ≤ (55/4)*base N/log (log N)^2 := by
  filter_upwards [RareCut.slow 9 1,ProfileSquares.asymptotics,
    FanScale.logs.eventually (eventually_ge_atTop 42)] with N hs hn hh
  change 42 ≤ log (log N) at hh
  have hl := zero_lt_one.trans_le hn.2.1
  have he := zero_lt_one.trans_le hn.2.2.1
  have hz : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  have hx : sqrt N ≤ dust N := by
    rw [dust,le_div_iff₀ (by positivity)]
    rw [one_mul] at hs
    exact (mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)).trans_eq (mul_self_sqrt hz.le)
  have hw : overhead N ≤ (9*(N:ℝ)^2*waste N + N*(3*N*dust N))/(2*base N^2) :=
    div_le_div_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity))
        (Nat.cast_nonneg _))) (by positivity)
  refine hw.trans ?_
  unfold base waste ShiftGeometry.cost dust
  field_simp
  linarith only [hh]

theorem small_drift {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 2*drift C N ≤ (1/4)*base N/log (log N)^2 := by
  filter_upwards [LongProfile.payment hc,ProfileSquares.asymptotics,
    TwistLevels.logpower 1 16] with N h hn hl
  have hp := zero_lt_one.trans_le hn.2.1
  have he := zero_lt_one.trans_le hn.2.2.1
  have hz : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  have h₁ : (1:ℝ) ≤ ProfileDivisors.level N := by
    exact_mod_cast (ProfileDivisors.positives hn.2.2.1).1
  have h₂ : drift C N ≤ 2 * ProfileTransfer.unitError N := by
    refine le_trans ?_ h
    unfold drift tolerance
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)
  have hy : 16*log (log N) ≤ log N ^ 2 := by
    rw [pow_one] at hl
    exact hl.trans (le_self_pow₀ hn.2.1 (by decide : 2 ≠ 0))
  refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold ProfileTransfer.unitError base
  field_simp
  linarith only [hy]

theorem corrected {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 2*drift C N + overhead N ≤ margin N := by
  filter_upwards [geometric,small_drift hc] with N h₁ h₂
  exact (add_le_add h₂ h₁).trans_eq (by unfold margin;ring)

theorem tends : Tendsto (fun N : ℕ => 14 / log (log N)^2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp FanScale.logs)

theorem linear {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, base N + margin N ≤ (1+ε)*base N := by
  filter_upwards [tends.eventually (gt_mem_nhds he),ProfileSquares.asymptotics] with N h hn
  change 14 / log (log N)^2 < ε at h
  rw [add_mul,one_mul,margin, mul_div_right_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.le (base_nonneg hn.2.1))

end
end QuotaScale
