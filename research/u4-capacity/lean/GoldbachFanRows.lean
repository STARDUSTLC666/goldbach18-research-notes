import GoldbachFanScale

/-!
# Summing the prime budget over all smaller factors
-/

namespace FanRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPrime

def allowance (a : ℝ) (N : ℕ) := ∑ p ∈ window a N, ((primes (N/(p:ℝ))).card:ℝ)

theorem local_bound {N p : ℕ} {a b : ℝ} (hb : slack b) (hn : 0 < N) (hl : 1 ≤ log N)
    (h₀ : 2 ≤ low a N) (hp : p ∈ window a N) (hr : log N ≤ 2*b*log (low a N))
    (h : ∀ x ≥ sqrt N, 1/b*(x/log x) ≤ (primes x).card ∧
      ((primes x).card:ℝ) ≤ b*(x/log x)) :
    (4/b*J N)*(log p / p) ≤ (primes (N/(p:ℝ))).card ∧
      ((primes (N/(p:ℝ))).card:ℝ) ≤ (4*b^2*J N)*(log p / p) := by
  obtain ⟨hw,hu,hp⟩ := (mem_band (by linarith : 0 ≤ low a N) (sqrt_nonneg N)).mp hp
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hv : sqrt N ≤ (N:ℝ)/p := (le_div_iff₀ hp').mpr
    ((mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _)))
  have hh := h _ hv
  have hL := zero_lt_one.trans_le hl
  have hb' := zero_lt_one.trans hb.1
  have h₁ : log N / 2 ≤ log ((N:ℝ)/p) := by
    rw [← log_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
    exact log_le_log (by positivity) hv
  have h₂ : log N ≤ 2*b*log p :=
    hr.trans (mul_le_mul_of_nonneg_left (log_le_log (by linarith) hw.le) (by positivity))
  have hy : 0 < log ((N:ℝ)/p) := by linarith
  have he : 4*log p * log ((N:ℝ)/p) ≤ log N ^ 2 := by
    rw [log_div (by positivity) hp'.ne']
    nlinarith only [sq_nonneg (log N - 2 * log p)]
  have hf : log N ^ 2 ≤ 4*b*log p * log ((N:ℝ)/p) := by
    linarith only [mul_le_mul h₂ h₁ (by positivity) (hL.le.trans h₂)]
  unfold J
  constructor
  · apply le_trans _ hh.1
    field_simp
    linarith only [he]
  · apply le_trans hh.2
    field_simp
    linarith only [hf]

theorem total {a b : ℝ} (ha : 0 ≤ a) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, 4*a/b^2 * V N - 16 * J N ≤ allowance a N ∧
      allowance a N ≤ (4*b^3*a)*V N + 64 * J N := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp (pi_pnt hb)
  filter_upwards [ProfileSquares.asymptotics,ratio a hb,main_weight ha hb,
    (grows a).eventually (eventually_ge_atTop 2),root.eventually (eventually_ge_atTop H)]
    with N hn hr hw h₀ ht
  have h (p : ℕ) (hp : p ∈ window a N) :=
    local_bound hb hn.1 hn.2.1 h₀ hp hr (fun _ hx => hH _ (ht.trans hx))
  have hl := sum_le_sum fun p hp => (h p hp).1
  have hu := sum_le_sum fun p hp => (h p hp).2
  rw [← mul_sum] at hl hu
  have hj := positive hn.1 hn.2.1
  have hp := zero_lt_one.trans hb.1
  change (4/b*J N)*weight (low a N) (sqrt N) ≤ allowance a N at hl
  change allowance a N ≤ (4*b^2*J N)*weight (low a N) (sqrt N) at hu
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw.1 (by positivity)).trans hl)
    have h₁ := mul_le_mul_of_nonneg_right hb.1.le hp.le
    unfold V
    field_simp
    linarith only [h₁]
  · refine (hu.trans (mul_le_mul_of_nonneg_left hw.2 (by positivity))).trans ?_
    unfold V
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hb.2 2) hj.le]

end
end FanRows
