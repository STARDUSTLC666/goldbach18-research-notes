import GoldbachQuotaUniform

/-!
# A matching upper estimate for the dyadic strip
-/

namespace QuotaUpperStrip
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow QuotaTriangle QuotaWindow

def upperSum (b : ℝ) := b*(log 2+(b-1)) + b - 1/b
def upperCoeff (b : ℝ) := 4*b^2 * upperSum b

theorem dyadic {b : ℝ} (hb : slack b) :
    ∀ᶠ y : ℝ in atTop, weight y (2*y) ≤ upperSum b := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (theta_pnt hb)
  have hh : 0 < b-1 := by linarith only [hb.1]
  filter_upwards [eventually_ge_atTop ((k:ℝ)+2),eventually_ge_atTop (b/(b-1))] with y hy hc
  let a := ⌊y⌋₊
  let n := ⌊2*y⌋₊
  have hy' : 0 < y := by linarith
  have ha : 0 < a := Nat.le_floor (by push_cast;linarith)
  have hn : a ≤ n := Nat.floor_mono (by linarith)
  have hk' : k ≤ a := Nat.le_floor (by linarith)
  have hu (i : ℕ) (hi : a ≤ i) := hk i (hk'.trans hi)
  have hp := (FanMertens.partial_sum hb ha hn hu).2
  have he : weight y (2*y) = logSum n - logSum a :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (PrimeWindow.nested hn))
  have hx : y ≤ b*a := by
    have ha' : y < (a:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [(div_le_iff₀ hh).mp hc,
      mul_lt_mul_of_pos_left ha' (zero_lt_one.trans hb.1)]
  have h₁ : log (n:ℝ) ≤ log (2*y) :=
    log_le_log (Nat.cast_pos.mpr (ha.trans_le hn)) (Nat.floor_le (by positivity))
  have h₂ := log_le_log hy' hx
  rw [log_mul (by norm_num) hy'.ne'] at h₁
  rw [log_mul (zero_lt_one.trans hb.1).ne' (Nat.cast_pos.mpr ha).ne'] at h₂
  have ht : log n-log a ≤ log 2+(b-1) := by
    linarith only [h₁,h₂,log_le_sub_one_of_pos (zero_lt_one.trans hb.1)]
  have hv := hp.trans (mul_le_mul_of_nonneg_left ht (zero_lt_one.trans hb.1).le)
  rw [he]
  unfold aux at hv
  unfold upperSum
  linarith only [hv,(hu n hn).2,(hu a le_rfl).1]

theorem strip {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, slots N (stripe C N) ≤ upperCoeff b * J N := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp (pi_pnt hb)
  filter_upwards [ProfileSquares.asymptotics,ratio (C+1) hb,widening hc,
    (grows (C+1)).eventually (eventually_ge_atTop 2),root.eventually (eventually_ge_atTop H),
    (grows (C+1)).eventually (QuotaUpperStrip.dyadic hb)] with N hn hr hw hy ht hd
  have hs : stripe C N ⊆ window (C+1) N :=
    sdiff_subset_sdiff (QuotaWindow.nested hw) (Subset.refl _)
  have hp (p : ℕ) (h : p ∈ stripe C N) :=
    (FanRows.local_bound hb hn.1 hn.2.1 hy (hs h) hr (fun _ hx => hH _ (ht.trans hx))).2
  have he := sum_le_sum hp
  rw [← mul_sum] at he
  have hj := positive hn.1 hn.2.1
  rw [upperCoeff,mul_right_comm]
  exact he.trans (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4*b^2 * J N))

end
end QuotaUpperStrip
