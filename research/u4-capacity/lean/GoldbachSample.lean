import GoldbachSmoothPrimes
import GoldbachVariance

/-!
# Rounding a smoothed block of primes with square-root error
-/

namespace SmoothWindow
open Finset Filter Real GoldbachR581 TwistLevels PrimeTest RoundTests
  PrimeWindow PrimeLayer PrimeFamilies PrimeBand TruncatedProducts ResidueSwap SwapAveraging
open LixiangAnalyticNumberTheory.DirichletLFunctions
  LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
noncomputable section

theorem center : ∀ᶠ x : ℝ in atTop, 10*x ≤ ∑ p ∈ block x, raw x p := by
  filter_upwards [((tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).eventually
    (tendsto_nat_floor_atTop.eventually theta_bounds),
    ((tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 30))).eventually
      (tendsto_nat_floor_atTop.eventually theta_bounds),eventually_ge_atTop 1] with x h₁ h₂ hx
  have hp : 0 < x := by linarith
  have hs : PrimeBand.band (2*x) (30*x) ⊆ block x := by
    intro p h
    obtain ⟨hl,hu,hp'⟩ := (mem_band (by positivity : 0 ≤ 2*x) (by positivity : 0 ≤ 30*x)).mp h
    exact (PrimeTest.mem hx).mpr ⟨by linarith,by linarith,hp'⟩
  have he : (∑ p ∈ PrimeBand.band (2*x) (30*x), raw x p) =
      ∑ p ∈ PrimeBand.band (2*x) (30*x), log p := by
    refine sum_congr rfl fun p h => ?_
    obtain ⟨hl,hu,_⟩ := (mem_band (by positivity : 0 ≤ 2*x) (by positivity : 0 ≤ 30*x)).mp h
    rw [raw,plateau hp hl.le hu,mul_one]
  have hm : primes (2*x) ⊆ primes (30*x) := nested (Nat.floor_mono (by linarith))
  have ht : (∑ p ∈ PrimeBand.band (2*x) (30*x), log p) + theta ⌊2*x⌋₊ =
      theta ⌊30*x⌋₊ := sum_sdiff hm
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => range.1))
  rw [he]
  have hl : (⌊30*x⌋₊:ℝ)/2 ≤ theta ⌊30*x⌋₊ := h₂.1
  have hu : theta ⌊2*x⌋₊ ≤ 2*(⌊2*x⌋₊:ℝ) := h₁.2
  linarith [Nat.floor_le (by positivity : 0 ≤ 2*x),Nat.lt_floor_add_one (30*x)]

theorem normalized {N : ℕ} {x : ℝ} (hl : 0 < L N) (hx : 1 ≤ x) (hu : 32*x ≤ N)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ N)
    {K : ℝ} (hk : ‖mangoldtSum χ.primitiveCharacter (shift x)‖ ≤ K*√x*L N) :
    ‖weighted χ (block x) (w N x)‖ ≤ (K+13)*√x := by
  have he : (L N:ℂ)*weighted χ (block x) (w N x) = weighted χ (block x) (raw x) := by
    unfold weighted
    rw [mul_sum]
    refine sum_congr rfl fun p h => ?_
    rw [w,ite_eq_left h,Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast hl.ne')]
  have hb := powers χ.primitiveCharacter hx
  have h₁ : √(32*x) ≤ 6*√x := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (by positivity)
  have h₂ : log (32*x) ≤ L N := log_le_log (by linarith) hu
  have h₃ := mul_le_mul h₁ h₂ (log_nonneg (by linarith)) (by positivity)
  have h₄ := norm_le_norm_sub_add (weighted χ (block x) (raw x))
    (weighted χ.primitiveCharacter (block x) (raw x))
  have h₅ := norm_le_norm_sub_add (weighted χ.primitiveCharacter (block x) (raw x))
    (mangoldtSum χ.primitiveCharacter (shift x))
  rw [norm_sub_rev] at hb
  apply le_of_mul_le_mul_left _ hl
  rw [← abs_of_pos hl,← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,he,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
  linarith only [hk,h₄,h₅,reduce χ hx hq,hb,h₃,le_mul_of_one_le_left hl.le (one_le_sqrt.mpr hx)]

def Valid (N : ℕ) (U : ℕ → Prop) (K x : ℝ) (S : Finset ℕ) : Prop :=
  S ⊆ block x ∧ 8*x ≤ S.card*L N ∧ S.card*L N ≤ 256*x ∧
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), U q →
    (χ = 1 → ‖test χ S - (S.card:ℂ)‖ ≤ 4) ∧ (χ ≠ 1 → ‖test χ S‖ ≤ K*√x)

def Every (N : ℕ) (U : ℕ → Prop) (K : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → root N ≤ x^2 → 32*x ≤ N → ∃ S, Valid N U K x S

theorem every (k : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ U : ℕ → Prop,
    (∀ q, U q → (q:ℝ) ≤ N) → LocalStrip.ClosedUnder U → ¬ Far N k U → Every N U K := by
  obtain ⟨K,hK,h⟩ := primitive k
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    (center.and ((TwistLevels.powers 1 2080).and (eventually_ge_atTop 2)))
  refine ⟨520+(K+13),by linarith,?_⟩
  filter_upwards [ManyLayers.intervals,grow.eventually (eventually_ge_atTop 2),
    roots.eventually (eventually_ge_atTop (Y^2)),eventually_ge_atTop 1]
    with N hg hl hr hn
  intro U hu hd hf x hx hx' hv
  obtain ⟨h₁,_,h₂⟩ := hg x hx hx' hv
  obtain ⟨hm,hs,hy⟩ := hY x (by nlinarith)
  have hl' : 0 < L N := by linarith
  have hlog : L N ≤ 4*log x := by
    have hh := log_le_log (show 0 < root N from sqrt_pos.mpr (by exact_mod_cast hn)) hx'
    rw [root,Real.log_sqrt (Nat.cast_nonneg _),Real.log_pow] at hh
    norm_num at hh
    unfold L
    linarith
  rw [pow_one] at hs
  have hw := weight (by linarith : 1 ≤ L N) h₁ hv
  have hu' : mass (block x) (w N x) ≤ (block x).card := by
    simpa [mass] using sum_le_sum (s:=block x) (fun p _ => (hw p).2)
  have hm' : 10*x ≤ mass (block x) (w N x)*L N := by
    refine hm.trans_eq ?_
    unfold mass
    rw [sum_mul]
    refine sum_congr rfl fun p h => ?_
    rw [w,ite_eq_left h,div_mul_cancel₀ _ hl'.ne']
  obtain ⟨S,hS,hc,ht⟩ := MassRound.pick (by exact_mod_cast hn : 1 ≤ (N:ℝ)) hl
    (by linarith : L N ≤ √x) (block x) _ hw ((mul_le_mul_of_nonneg_right hu' hl'.le).trans h₂)
  refine ⟨S,hS,?_,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hS)) hl'.le).trans h₂,
    fun q _ χ hq => ⟨fun e => ?_, fun hχ => ?_⟩⟩
  · linarith only [hm',mul_le_mul_of_nonneg_right (abs_le.mp hc).1 hl'.le,
      mul_le_mul_of_nonneg_right (show 520*L N ≤ √x by linarith) (sqrt_nonneg x),Real.mul_self_sqrt hx.le,hx]
  · subst χ
    exact divisor_count hS h₁ hl' hlog (hu q hq)
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h₃ := three_le_conductor_of_ne_one hχ
  have hc' := hd hq χ.conductor_dvd_level
  have hp := χ.primitiveCharacter_isPrimitive
  have hk := h (by linarith : 1 ≤ L N) hf χ.primitiveCharacter h₃ hc' (hu _ hc') hp
    (isPrimitive_ne_one hp (by omega)) hy (by linarith : x ≤ N)
  exact (norm_le_norm_sub_add _ (weighted χ (block x) (w N x))).trans
    ((add_le_add (ht q χ (by exact_mod_cast hu q hq)) (normalized hl' h₁ hv χ (hu q hq) hk)).trans_eq
      (add_mul _ _ _).symm)

end
end SmoothWindow
