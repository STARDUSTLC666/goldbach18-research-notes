import GoldbachQuotaStrip

/-!
# Principal-character expenditure in the dyadic strip
-/

namespace QuotaPrime
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow QuotaTriangle QuotaWindow

def expense (b : ℝ) := (4*b^2-2/b)*b
def unit (N : ℕ) := sqrt N / log N

theorem counts {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop,
      2/b * (cutoff C N/log N) ≤ (primes (cutoff C N)).card ∧
      ((primes (2*cutoff C N)).card:ℝ) ≤ (4*b^2)*(cutoff C N/log N) ∧
      2/b * unit N ≤ (primes (sqrt N)).card := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp (pi_pnt hb)
  filter_upwards [ProfileSquares.asymptotics,ratio (C+1) hb,widening hc,
    (grows (C+1)).eventually (eventually_ge_atTop 2),
    (grows (C+1)).eventually (eventually_ge_atTop H)] with N hn hr hw hy ht
  let y := cutoff C N
  have h₀ := zero_lt_one.trans hb.1
  have hl := zero_lt_one.trans_le hn.2.1
  have hy' : 1 < y := lt_of_lt_of_le (by norm_num) hy
  have hp := zero_lt_one.trans hy'
  have hh : 0 < log y := log_pos hy'
  have hs : y ≤ sqrt N := (show y ≤ 2*y by linarith).trans hw
  have ha : log y ≤ log N / 2 := (log_le_log hp hs).trans_eq (log_sqrt (Nat.cast_nonneg _))
  have h₂ : 0 < log (2*y) := log_pos (by linarith)
  change log N ≤ 2*b*log y at hr
  have hc' : log N ≤ 2*b*log (2*y) :=
    hr.trans (mul_le_mul_of_nonneg_left (log_le_log hp (by linarith)) (by positivity))
  refine ⟨le_trans ?_ (hH y ht).1,
    (hH (2*y) (ht.trans (by linarith : y ≤ 2*y))).2.trans ?_,
    le_trans ?_ (hH _ (ht.trans hs)).1⟩
  · change 2/b * (y/log N) ≤ 1/b * (y/log y)
    field_simp
    linarith only [ha]
  · change b*(2*y / log (2*y)) ≤ 4*b^2 * (y / log N)
    field_simp
    linarith only [hc']
  · rw [log_sqrt (Nat.cast_nonneg _),unit]
    exact le_of_eq (by ring)

theorem product {N : ℕ} (C : ℝ) (hl : 1 ≤ log N) :
    (cutoff C N/log N)*tolerance C N = J N := by
  have hp := zero_lt_one.trans_le hl
  unfold cutoff tolerance J
  rw [(basic hl).1,rpow_add_one hp.ne']
  have hz : 0 < (log N)^C := by positivity
  field_simp
  nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]

theorem charge {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop,
      (stripe C N).card * (tolerance C N+1) ≤ expense b * J N := by
  have hh : 0 < b-1 := by linarith only [hb.1]
  filter_upwards [counts hc hb,ProfileSquares.asymptotics,
    root.eventually (eventually_ge_atTop (1/(b-1))),ready (C+1)] with N h hn hs hy
  have hz : 0 ≤ cutoff C N := hy.1
  have hw := QuotaWindow.nested (show cutoff C N ≤ 2*cutoff C N by linarith)
  have he : ((stripe C N).card:ℝ) + (primes (cutoff C N)).card = (primes (2*cutoff C N)).card := by
    unfold stripe band
    exact_mod_cast card_sdiff_add_card_eq_card hw
  have hd : ((stripe C N).card:ℝ) ≤ (4*b^2-2/b) * (cutoff C N/log N) := by
    linarith only [h.1,h.2.1,he]
  have ht : sqrt N ≤ tolerance C N :=
    le_mul_of_one_le_right (sqrt_nonneg _) (one_le_rpow hn.2.1 hc)
  have ht' : tolerance C N+1 ≤ b*tolerance C N := by
    linarith only [(div_le_iff₀ hh).mp (hs.trans ht)]
  have hp := (sqrt_nonneg _).trans ht
  refine (mul_le_mul hd ht' (by positivity) ((Nat.cast_nonneg _).trans hd)).trans_eq ?_
  rw [expense,← product C hn.2.1]
  ring

end
end QuotaPrime
