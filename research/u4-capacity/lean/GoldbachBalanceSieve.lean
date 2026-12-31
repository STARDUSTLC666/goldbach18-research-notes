import GoldbachBalanceLevels
import GoldbachBalanceEnvelope

/-!
# Keeping the full baseline saving while leaving room for an even moment
-/

namespace BalanceSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitDensity BalanceMask BalanceLevels PrimeFamilies ProductWeights EulerBounds
  ExplicitCertificates AvoidRows FactorLoss

theorem valid (N m : ℕ) : ProductWeights.valid (usable N m) zeros := by
  have hg : good (usable N m) := ClassLift.good_others _ _
  exact ⟨hg,fun p hp => singleton_subset_iff.mpr (mem_range.mpr (hg p hp).pos)⟩

theorem enough {N : ℕ} (h : Ready N) (m : ℕ) :
    1/2 ≤ share (usable N m) zeros (sieveLevel N) := by
  obtain ⟨ht,h₁,hz,_⟩ := sizes h
  apply half (valid N m) hz
  have he : load (usable N m) zeros = W (usable N m) := by
    simp only [load,W,freq,zeros,card_singleton,Nat.cast_one,div_eq_mul_inv,one_mul]
  rw [he,sieveLevel,Nat.cast_pow,log_pow]
  push_cast
  linarith only [PeelPrice.weighted (valid N m).1 ht.le (BalanceLevels.card _),h₁]

theorem upper (N m z : ℕ) : share (usable N m) zeros z ≤ 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    ProductWeights.pos (valid N m) _)).trans_eq (ProductWeights.total _ _)

theorem control {N : ℕ} (h : Ready N) (m : ℕ) :
    mass (usable N m) zeros ≤ 2*log (log N) := by
  let P := usable N m
  have hg := (valid N m).1
  obtain ⟨ht,_,_⟩ := sizes h
  have h₀ : 32 ≤ log N := by linarith only [h.hll,h.hL]
  have hp := zero_lt_one.trans_le h.hl
  have hx : log (cutoff N) ≤ log N / 512 :=
    (ProductLevels.floor_log (show 2 ≤ log N / 512 by linarith only [h.hll,h.hL])).2.2.2
  have h₁ : E P ≤ (log N)^2 := by
    refine (PeelPrice.product hg ht.le (BalanceLevels.card _)).trans ?_
    nlinarith only [h₀,hx,mul_nonneg hp.le (sub_nonneg.mpr h₀)]
  have h₂ : log (E P) ≤ 2*log (log N) := by
    have he := Real.log_le_log (zero_lt_one.trans_le (MaskCapacity.E_ge hg)) h₁
    rw [log_pow] at he
    exact_mod_cast he
  refine le_trans ?_ h₂
  rw [E,Real.log_prod (fun p hp' => (zero_lt_one.trans_le (factor_ge (hg p hp'))).ne')]
  refine sum_le_sum fun p h' => ?_
  have hl := zero_lt_one.trans_le (factor_ge (hg p h'))
  have hn : 0 < (p:ℝ) := Nat.cast_pos.mpr (hg p h').pos
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hl)
  simp only [freq,zeros,card_singleton,Nat.cast_one,factor,inv_div]
  exact le_of_eq (by field_simp;ring)

theorem density (N m : ℕ) :
    AvoidRows.density (usable N m) zeros * E (usable N m) = 1 := by
  have hh : DeficitMass.valid ∅ zeros := by simp [DeficitMass.valid]
  have he := exact_density (valid N m).1 (empty_subset _) hh
  have h₀ : ProductProfile.blocked ∅ zeros = zeros := by funext p; simp [ProductProfile.blocked,zeros]
  simpa [h₀,remaining] using he

end
end BalanceSieve
