import GoldbachQuotaWindow

/-!
# A lower bound on the old allowance in the strip from y to twice y
-/

namespace QuotaStrip
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow QuotaTriangle QuotaWindow

def lowerSum (b : ℝ) := 1/b*(log 2-(b-1)) + 1/b - b
def coeff (b : ℝ) := 4/b * lowerSum b

theorem dyadic {b : ℝ} (hb : slack b) :
    ∀ᶠ y : ℝ in atTop, lowerSum b ≤ weight y (2*y) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (theta_pnt hb)
  have h₀ := zero_lt_one.trans hb.1
  have hh : 0 < b-1 := by linarith only [hb.1]
  filter_upwards [eventually_ge_atTop ((k:ℝ)+2),eventually_ge_atTop (1/(b-1))] with y hy hc
  let a := ⌊y⌋₊
  let n := ⌊2*y⌋₊
  have hy' : 0 < y := by linarith
  have ha : 0 < a := Nat.le_floor (by push_cast;linarith)
  have hn : a ≤ n := Nat.floor_mono (by linarith)
  have hk' : k ≤ a := Nat.le_floor (by linarith)
  have hu (i : ℕ) (hi : a ≤ i) := hk i (hk'.trans hi)
  have hp := (FanMertens.partial_sum hb ha hn hu).1
  have he : weight y (2*y) = logSum n - logSum a :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (PrimeWindow.nested hn))
  have h₁ : log (2*y) ≤ log ((n:ℝ)+1) :=
    log_le_log (by positivity) (Nat.lt_floor_add_one _).le
  have h₂ : log ((a:ℝ)+1) ≤ log (b*y) := by
    apply log_le_log (by positivity)
    have h : (a:ℝ) ≤ y := Nat.floor_le hy'.le
    linarith only [h,(div_le_iff₀ hh).mp hc]
  rw [log_mul (by norm_num) hy'.ne'] at h₁
  rw [log_mul h₀.ne' hy'.ne'] at h₂
  have ht : log 2-(b-1) ≤ log ((n:ℝ)+1) - log ((a:ℝ)+1) := by
    linarith only [h₁,h₂,log_le_sub_one_of_pos h₀]
  have hv := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/b)).trans hp
  rw [he]
  unfold aux at hv
  unfold lowerSum
  linarith only [hv,(hu n hn).1,(hu a le_rfl).2]

theorem strip {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, coeff b * J N ≤ slots N (stripe C N) := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp (pi_pnt hb)
  filter_upwards [ProfileSquares.asymptotics,ratio (C+1) hb,widening hc,
    (grows (C+1)).eventually (eventually_ge_atTop 2),root.eventually (eventually_ge_atTop H),
    (grows (C+1)).eventually (dyadic hb)] with N hn hr hw hy ht hd
  have hs : stripe C N ⊆ window (C+1) N :=
    sdiff_subset_sdiff (QuotaWindow.nested hw) (Subset.refl _)
  have hp (p : ℕ) (h : p ∈ stripe C N) :=
    (FanRows.local_bound hb hn.1 hn.2.1 hy (hs h) hr (fun _ hx => hH _ (ht.trans hx))).1
  have he := sum_le_sum hp
  rw [← mul_sum] at he
  have hj := positive hn.1 hn.2.1
  have hb' := zero_lt_one.trans hb.1
  rw [coeff,mul_right_comm]
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4/b * J N)).trans he

end
end QuotaStrip
