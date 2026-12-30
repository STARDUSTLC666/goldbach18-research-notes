import GoldbachReserve

/-!
# Costs below every fixed positive power of log N
-/

namespace FineScale
open Filter Finset Real TwistLevels LocalStrip RestrictedStock NarrowLayers
  TwistBoost RoundTests SemiprimeReduction MaskCapacity
open scoped Classical
noncomputable section

def slack (ε : ℝ) := min ε 1 / 2
def index (a : ℕ) (ε : ℝ) := ((2*a+2:ℕ):ℝ)+ε
def allowance (N a : ℕ) (ε : ℝ) := err N (2*a+2) * L N ^ slack ε

theorem room {ε : ℝ} (hε : 0 < ε) :
    0 < slack ε ∧ slack ε ≤ 1 ∧ slack ε + slack ε ≤ ε := by
  unfold slack
  have h := min_le_left ε (1:ℝ)
  have h' := min_le_right ε (1:ℝ)
  exact ⟨by positivity,by linarith,by linarith⟩

theorem slow {s : ℝ} (hs : 0 < s) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, R * ell N ≤ L N^s := by
  have hg : Tendsto (fun x : ℝ => log x / x^s) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (1:ℝ) hs).tendsto_div_nhds_zero
  filter_upwards [grow.eventually ((hg.const_mul R).eventually
    (gt_mem_nhds (by simp : R*(0:ℝ) < 1))), grow.eventually (eventually_gt_atTop 0)]
    with N h hl
  change R*(log (L N) / L N^s) < 1 at h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
  exact h.le

theorem boost_price {s : ℝ} (hs : 0 < s) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, (4:ℝ)^t ≤ M*ell N → cost t ≤ L N^s := by
  filter_upwards [grow.eventually (eventually_ge_atTop 2),
    grow₂.eventually (eventually_ge_atTop (49*M/s^2))] with N hl he
  intro t ht
  have he' : 0 < ell N := Real.log_pos (by linarith : 1 < L N)
  have hp : 0 < L N := by linarith
  have hb : ((2^t:ℕ):ℝ)^2 = 4^t := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm t,pow_mul]
    norm_num
  have hu : ((2^t:ℕ):ℝ) * 7 ≤ s*ell N := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hs)).mp he
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hb]
    linarith only [ht,mul_le_mul_of_nonneg_right hh he'.le]
  refine (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp]
  exact (mul_le_mul_of_nonneg_left (show log 8 ≤ 7 by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]) (Nat.cast_nonneg _)).trans hu

theorem enough (a : ℕ) {ε : ℝ} (hε : 0 < ε) (K M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, (4:ℝ)^t ≤ M*ell N →
      cost t * (2*budget N a K) ≤ allowance N a ε := by
  have hs : 0 < slack ε / 2 := half_pos (room hε).1
  filter_upwards [boost_price hs M,slow hs (2*(128+K^2)),grow.eventually (eventually_gt_atTop 1)]
    with N hc he hl
  intro t ht
  have hl' : 0 < L N := by linarith
  have hh : 0 < ell N := log_pos hl
  have hp : 0 ≤ err N (2*a+2) := by unfold err root; positivity
  have h := mul_le_mul (hc t ht) he (by positivity) (by positivity)
  rw [← Real.rpow_add hl',add_halves] at h
  unfold budget rate allowance
  linarith only [mul_le_mul_of_nonneg_left h hp]

theorem rules (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, margin N ≤ allowance N a ε ∧
      err N (2*a+2) ≤ allowance N a ε ∧ allowance N a ε ≤ err N (2*a+3) ∧
      21*allowance N a ε ≤ tolerance (index a ε) N := by
  obtain ⟨hs,h₁,h₂⟩ := room hε
  filter_upwards [slow hs 21,grow₂.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_ge_atTop 12)] with N hv he hl
  have hh : 1 ≤ L N := by linarith
  have hp : 0 < L N := by linarith
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  have hl' : 21 ≤ L N ^ slack ε := by linarith
  have hx : err N (2*a+2) ≤ allowance N a ε :=
    le_mul_of_one_le_right (by unfold err; positivity) (by linarith)
  refine ⟨le_trans ?_ hx,hx,?_,?_⟩
  · have h : 12*L N ≤ L N^(2*a+2) := (show 12*L N ≤ L N^2 by nlinarith).trans
      (pow_le_pow_right₀ hh (by omega))
    change 12*root N*L N ≤ root N * L N^(2*a+2)
    linarith only [mul_le_mul_of_nonneg_left h hr]
  · unfold allowance err
    rw [show 2*a+3=2*a+2+1 by omega,pow_succ _ (2*a+2),← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((rpow_le_rpow_of_exponent_le hh h₁).trans_eq
      (rpow_one _)) (by positivity)
  · have h : 21*L N^slack ε ≤ L N^ε :=
      (mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ L N^slack ε)).trans
        ((rpow_add hp _ _).symm.le.trans (rpow_le_rpow_of_exponent_le hh h₂))
    change 21 * (root N * L N^(2*a+2) * L N^slack ε) ≤
      root N * L N^(((2*a+2:ℕ):ℝ)+ε)
    rw [rpow_add hp,rpow_natCast]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ root N*L N^(2*a+2) by positivity)]

def volume (N : ℕ) := L N * base N

theorem vol (N : ℕ) : volume N * L N^2 = N * ell N := by
  by_cases hp : L N = 0
  · change volume N * L N^2 = N * Real.log (L N)
    simp [hp]
  change L N * ((N:ℝ)*ell N/L N^3) * L N^2 = _
  field_simp

theorem negligible (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 6*8589934592*allowance N a ε * L N^2 ≤ volume N := by
  filter_upwards [power (2*a+7) (6*8589934592),grow.eventually (eventually_ge_atTop 1),
    grow₂.eventually (eventually_ge_atTop 1),rules a hε] with N h hl he hε'
  have hp : 0 < L N := by linarith
  have hs : (root N)^2 = (N:ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have hr : 0 ≤ root N := Real.sqrt_nonneg _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [vol]
  rw [show 2*a+7=2*a+3+4 by omega,pow_add] at h
  have hh := hε'.2.2.1
  unfold err at hh
  linarith only [mul_le_mul_of_nonneg_left h hr,hs,le_mul_of_one_le_right
    (Nat.cast_nonneg (α:=ℝ) N) he,mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ L N^4)]

theorem background (a : ℕ) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ budget N a K ∧ 2*budget N a K ≤ allowance N a ε ∧
      0 ≤ allowance N a ε ∧ 6*8589934592*allowance N a ε ≤ base N ∧
      8192 * L N^2 * allowance N a ε ≤ volume N := by
  filter_upwards [negligible a hε,enough a hε K 1,grow.eventually (eventually_ge_atTop 2),
    grow₂.eventually (eventually_ge_atTop 1)] with N h he hl hv
  have hp : 0 < L N := by linarith
  have hn : 0 ≤ allowance N a ε := by unfold allowance err root; positivity
  have hb : 0 ≤ budget N a K := by
    have : 0 < ell N := by linarith
    unfold budget rate err root
    positivity
  have hh := he 0 (by simpa using hv)
  rw [show cost 0 = 1 by norm_num [cost],one_mul] at hh
  refine ⟨hb,hh,hn,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    have hx : L N ≤ L N^2 := le_self_pow₀ (by linarith) (by decide)
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans (h.trans_eq (by unfold volume; ring))
  linarith only [h,mul_nonneg hn (sq_nonneg (L N))]

end
end FineScale
