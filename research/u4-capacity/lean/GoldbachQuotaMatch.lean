import GoldbachQuotaUpperStrip

/-!
# The order and coefficient of the improvement for the two explicit bounds
-/

namespace QuotaMatch
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow QuotaTriangle QuotaWindow QuotaStrip QuotaPrime QuotaUpperStrip

def upper (b : ℝ) := 2*b^2 + upperCoeff b - (4/b-2*b^2)

theorem payment {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop,
      (4/b - 2*b^2) * J N ≤ (stripe C N).card * (tolerance C N+1) ∧
      triangle (tailSet C N) ≤ 2*b^2 * J N := by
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
  have ha : log (2*y) ≤ log N / 2 :=
    (log_le_log (by positivity) hw).trans_eq (log_sqrt (Nat.cast_nonneg _))
  have h₂ : 0 < log (2*y) := log_pos (by linarith)
  change log N ≤ 2*b*log y at hr
  have hu : ((primes y).card:ℝ) ≤ 2*b^2*(y/log N) := by
    refine (hH y ht).2.trans ?_
    field_simp
    linarith only [hr]
  have hv : 4/b * (y/log N) ≤ ((primes (2*y)).card:ℝ) := by
    refine le_trans ?_ (hH (2*y) (ht.trans (by linarith : y ≤ 2*y))).1
    rw [mul_comm 2 y] at ha h₂ ⊢
    field_simp
    linarith only [ha]
  have he : ((stripe C N).card:ℝ) + (primes y).card = (primes (2*y)).card := by
    unfold stripe band
    exact_mod_cast card_sdiff_add_card_eq_card
      (QuotaWindow.nested (show y ≤ 2*y by linarith))
  have hd : (4/b-2*b^2) * (y/log N) ≤ ((stripe C N).card:ℝ) := by
    linarith only [hu,hv,he]
  constructor
  · have ht' : 0 ≤ tolerance C N := by unfold tolerance;positivity
    rw [← QuotaPrime.product C hn.2.1,← mul_assoc]
    exact mul_le_mul hd (le_add_of_nonneg_right zero_le_one) ht' (Nat.cast_nonneg _)
  have h₁ : ((tailSet C N).card:ℝ) ≤ 2*b*QuotaPrime.unit N := by
    have hsub : tailSet C N ⊆ primes (sqrt N) := sdiff_subset
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((hH _ (ht.trans hs)).2.trans_eq ?_)
    rw [log_sqrt (Nat.cast_nonneg _),QuotaPrime.unit]
    ring
  have hm := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  rw [mul_pow,QuotaGain.square] at hm
  rw [exact_count]
  linarith only [hm,Nat.cast_nonneg (α:=ℝ) (tailSet C N).card]

theorem match_upper {b C : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, old C N - revised C N ≤ upper b * J N := by
  filter_upwards [payment hc hb,QuotaUpperStrip.strip hc hb,ready (C+1),widening hc]
    with N hp ht hr hw
  rw [QuotaWindow.split (C:=C) hr.1 hw]
  unfold upper
  linarith only [hp.1,hp.2,ht]

theorem asymptotic {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun N => (old C N - revised C N)/J N) atTop (𝓝 (4*log 2)) := by
  have hu : ContinuousAt upper 1 := by
    unfold upper upperCoeff upperSum
    fun_prop (disch := norm_num)
  have he : upper 1 = 4*log 2 := by
    unfold upper upperCoeff upperSum
    norm_num
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨u,hu',hu''⟩ := exists_between ha
    filter_upwards [QuotaUniform.save hc hu'',ProfileSquares.asymptotics] with N h hn
    exact hu'.trans_le ((le_div_iff₀ (positive hn.1 hn.2.1)).mpr (by linarith only [h]))
  intro a ha
  obtain ⟨b,hb,hh⟩ := narrow (f:=upper) (b:=a) hu (by rwa [he])
  filter_upwards [match_upper hc hb,ProfileSquares.asymptotics] with N h hn
  exact lt_of_le_of_lt ((div_le_iff₀ (positive hn.1 hn.2.1)).mpr h) hh

end
end QuotaMatch
