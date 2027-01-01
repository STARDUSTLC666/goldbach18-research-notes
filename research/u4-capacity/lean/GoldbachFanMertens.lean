import GoldbachFanPrime

/-!
# Uniform weighted prime sums on short multiplicative intervals
-/

namespace FanMertens
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open PrimeWindow FanPrime

theorem logstep {x : ℝ} (hp : 0 < x) :
    1/(x+1) ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ 1/x := by
  have hh : 0 < x+1 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hp hh)
  rw [log_div hp.ne' hh.ne',show x/(x+1)-1 = -(1/(x+1)) by field_simp;ring] at h
  refine ⟨by linarith,?_⟩
  rw [← log_div hh.ne' hp.ne']
  exact (log_le_sub_one_of_pos (div_pos hh hp)).trans_eq (by field_simp;ring)

theorem partial_sum {b : ℝ} (hb : slack b) {a n : ℕ} (ha : 0 < a) (h : a ≤ n)
    (hu : ∀ i ≥ a, 1/b ≤ theta i / i ∧ theta i / i ≤ b) :
    1/b*(log ((n:ℝ)+1) - log ((a:ℝ)+1)) ≤ aux n - aux a ∧
      aux n - aux a ≤ b*(log n - log a) := by
  have hp := zero_lt_one.trans hb.1
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hn := ha.trans_le h
    have e := step n hn
    have h₁ := (logstep (Nat.cast_pos (α:=ℝ) |>.mpr hn)).1
    have h₂ := (logstep (by positivity : 0 < (n:ℝ)+1)).2
    have hl := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1/b)
    have hh := mul_le_mul_of_nonneg_left h₁ hp.le
    have hv := mul_le_mul_of_nonneg_right (hu n h).1 (by positivity : 0 ≤ 1/((n:ℝ)+1))
    have hw := mul_le_mul_of_nonneg_right (hu n h).2 (by positivity : 0 ≤ 1/((n:ℝ)+1))
    push_cast
    constructor <;> linarith only [e,hl,hh,hv,hw,ih.1,ih.2]

theorem bounds {b : ℝ} (hb : slack b) :
    ∀ᶠ y : ℝ in atTop, ∀ z ≥ y, 1/b*(log z-log y)-4 ≤ weight y z ∧
      weight y z ≤ b*(log z-log y)+4 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (theta_pnt hb)
  filter_upwards [eventually_ge_atTop ((k:ℝ)+2)] with y hy
  intro z hz
  let a := ⌊y⌋₊
  let n := ⌊z⌋₊
  have ha : 0 < a := Nat.le_floor (by push_cast;linarith)
  have hy' : 2 ≤ y := by linarith
  have hn : a ≤ n := Nat.floor_mono hz
  have hk' : k ≤ a := Nat.le_floor (by linarith)
  have hu (i : ℕ) (hi : a ≤ i) := hk i (hk'.trans hi)
  have h := partial_sum hb ha hn hu
  have he : weight y z = logSum n - logSum a :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (nested hn))
  have hp := zero_lt_one.trans hb.1
  have h₀ := one_div_le_one_div_of_le zero_lt_one hb.1.le
  have hz' : 0 < z := by linarith
  have hl : log z ≤ log ((n:ℝ)+1) := log_le_log hz' (Nat.lt_floor_add_one _).le
  have hd : log ((a:ℝ)+1) ≤ log y + 1 := by
    have hw := (logstep (Nat.cast_pos (α:=ℝ) |>.mpr ha)).2
    have hv := one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast ha : (1:ℝ) ≤ a)
    linarith [ (PrimeBand.log_floor hy').2,show log (a:ℝ) ≤ log y from (log_floor hy').2]
  have hx := mul_le_mul_of_nonneg_left (sub_le_sub hl hd) (by positivity : 0 ≤ 1/b)
  have hr : log (n:ℝ) - log (a:ℝ) ≤ log z - (log y - 1) :=
    sub_le_sub (log_floor (hy'.trans hz)).2 (log_floor hy').1
  have ht := mul_le_mul_of_nonneg_left hr hp.le
  rw [he]
  unfold aux at h
  constructor <;> linarith only [h.1,h.2,hx,ht,(hu n hn).1,(hu n hn).2,(hu a le_rfl).1,
    (hu a le_rfl).2,hb.2,h₀,show 0 < 1/b by positivity]

end
end FanMertens
