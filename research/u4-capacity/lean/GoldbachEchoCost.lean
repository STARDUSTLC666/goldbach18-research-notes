import GoldbachEchoTransfer

/-!
# Paying for the change of both summands at the square root scale
-/

namespace EchoCost
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoTransfer EchoShape

variable {N : ℕ} {C : ℝ}

theorem room (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 64 * (log N ^ C * log N ^ (5:ℕ)) ≤ sqrt (sqrt N) := by
  filter_upwards [scale_bound (C+1),TwistLevels.grow.eventually (eventually_ge_atTop 4096)]
    with N h hL
  change 4096 ≤ log N at hL
  have h₁ : 1 ≤ log N := by linarith only [hL]
  have h₂ := zero_lt_one.trans_le h₁
  let v := log N ^ C * log N ^ (5:ℕ)
  have hv : 4096 ≤ v := hL.trans
    ((le_self_pow₀ h₁ (by decide : (5:ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow h₁ hc)))
  have he : smoothScale (C+1) N = v := by
    rw [smoothScale,Real.rpow_add h₂,Real.rpow_one]
    unfold v
    ring
  rw [he] at h
  apply Real.le_sqrt_of_sq_le
  change (64*v)^2 ≤ _
  linarith only [h,mul_le_mul_of_nonneg_right hv (sq_nonneg v)]

theorem pay (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 2*error C N ≤ scale N * volume N / log N := by
  filter_upwards [room hc,plentiful,ProfileSquares.asymptotics] with N he hp h
  have hn := h.1
  have hl := zero_lt_one.trans_le h.2.1
  have hll := h.2.2.1
  have hs : 0 ≤ scale N := by unfold scale;positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hs) hl.le)
  have hx : 64 * (log N ^ C * log N ^ (5:ℕ)) * (sqrt (sqrt N)*sqrt N) ≤ N := by
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ sqrt (sqrt N)*sqrt N)).trans_eq ?_
    rw [← mul_assoc,Real.mul_self_sqrt (sqrt_nonneg _),Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hy := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) (one_le_pow₀ (n:=2) hll)
  unfold error tolerance scale
  field_simp
  linarith only [hx,hy]

theorem length {J : Finset ℕ} (hn : 1 ≤ N) (hL : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hp : (N:ℝ)/(4*log N) ≤ volume N)
    (hw : (J.card:ℝ) * (1/log N)^2 * scale N * volume N ≤ (2*(N:ℝ))^2) :
    (J.card:ℝ) ≤ 16 * log N^6 / log (log N)^2 := by
  have hu : 0 < log N := zero_lt_one.trans_le hL
  have hm : 0 < log (log N) := zero_lt_one.trans_le hll
  have hh := (mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (J.card:ℝ)*(1/log N)^2*scale N by unfold scale;positivity)).trans hw
  unfold scale at hh
  field_simp at hh ⊢
  linarith only [hh]

end
end EchoCost
