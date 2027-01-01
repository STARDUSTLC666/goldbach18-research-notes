import GoldbachFanFactor

/-!
# The principal tests hold uniformly inside any narrower window
-/

namespace FanRange
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool FanFactor

theorem bounds {a C : ℝ} (ha : 0 ≤ a) (hb : a < C+1) :
    ∀ᶠ N : ℕ in atTop, 0 < low a N ∧ sqrt N ≤ low a N ^ 2 ∧
      ((primes (high a N)).card:ℝ) ≤ tolerance C N := by
  have ht : Tendsto (high a) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ FanScale.root
    filter_upwards [ProfileSquares.asymptotics] with N hn
    exact (cut ha hn.2.1).2
  have ht' := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually pi_bounds,ht'.eventually (eventually_ge_atTop 4),
    ProfileSquares.asymptotics,scale_bound (a-4)] with N h ht hn hs
  change 4 ≤ (log N)^(C+1-a) at ht
  have hl := hn.2.1
  have hp := zero_lt_one.trans_le hl
  have hr : 0 < sqrt N := sqrt_pos.mpr (Nat.cast_pos.mpr hn.1)
  have hm : smoothScale (a-4) N = (log N)^a := by
    rw [smoothScale,← rpow_add_natCast hp.ne']
    norm_num
  rw [hm] at hs
  have hy : 0 < (log N)^a := by positivity
  rw [(basic hl).1]
  refine ⟨div_pos hr hy,?_,h.2.trans ?_⟩
  · rw [div_pow,le_div_iff₀ (by positivity),sq (sqrt N)]
    apply mul_le_mul_of_nonneg_left _ hr.le
    exact (pow_le_pow_right₀ (one_le_rpow hl ha) (by decide : 2 ≤ 3)).trans hs
  · have hlog := log_le_log hr (cut ha hl).2
    rw [log_sqrt (Nat.cast_nonneg _)] at hlog
    refine (div_le_div_of_nonneg_left
      (by have := hr.trans_le (cut ha hl).2; positivity) (by positivity) hlog).trans ?_
    rw [div_le_iff₀ (by positivity),(basic hl).2,tolerance]
    rw [rpow_sub hp,rpow_add_one hp.ne',le_div_iff₀ hy] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hr.le]

theorem passes {a C : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hb : a < C+1) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → A ⊆ pool a N →
      Principal C N D A := by
  filter_upwards [bounds ha hb,ProfileSquares.asymptotics] with N h hn
  intro D A hs hu q hq hq'
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (losses_prime hq (fun d he => (hs.1 d he).1))
  have hw : sqrt N ≤ tolerance C N :=
    le_mul_of_one_le_right (sqrt_nonneg _) (one_le_rpow hn.2.1 hc)
  have hj := Nat.cast_le (α:=ℝ) |>.mpr (FanFactor.count hu h.1 hq (hq'.trans h.2.1))
  rw [gap_formula q hs.2.2.1,abs_le]
  constructor
  · exact neg_le_sub_iff_le_add.mpr ((hj.trans h.2.2).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  · exact (sub_le_self _ (by positivity)).trans (hd.trans (hq'.trans hw))

end
end FanRange
