import GoldbachMaskDepth

/-!
# Character tests survive a common system of excluded classes up to a controlled error
-/

namespace MaskTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows AvoidScale MaskDepth ExplicitCertificates PeelRows
open MaskSplit (cut)

theorem second {C : ℝ} {N m : ℕ} (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N) (hm : 1 ≤ m)
    (hx : (m:ℝ)*width N^trunc N ≤ (level N:ℝ)^6)
    (h : (level N:ℝ)^6 * (tolerance (C+10) N + 1) ≤ 2*SliceTail.err N) :
    (log N)^10 * ((4*tolerance C N+1)*width N^trunc N) ≤ 10*SliceTail.err N/m := by
  have hp := zero_lt_one.trans_le hl
  have hw : 0 ≤ width N := (exp_pos _).le
  have ht : 0 ≤ tolerance C N := by unfold tolerance; positivity
  have h₀ : 1 ≤ tolerance C N := by
    have h₁ : 1 ≤ sqrt N := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
    exact one_le_mul_of_one_le_of_one_le h₁ (Real.one_le_rpow hl (by positivity))
  have he : tolerance (C+10) N = tolerance C N * (log N)^10 := by
    unfold tolerance
    rw [Real.rpow_add hp]
    norm_num
    ring
  have ht' : 0 ≤ tolerance (C+10) N := by rw [he]; positivity
  rw [le_div_iff₀' (Nat.cast_pos (α:=ℝ) |>.mpr hm)]
  calc
    _ = (m * width N^trunc N) * ((4*tolerance C N+1)*(log N)^10) := by ring
    _ ≤ (level N:ℝ)^6 * (5*tolerance (C+10) N) := by
      apply mul_le_mul hx _ (by positivity) (by positivity)
      rw [he,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by linarith only [h,show 0 ≤ (level N:ℝ)^6 by positivity]

theorem mask {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ J : Marks, cost N J ≤ 5*log (log N) → ∀ m : ℕ, 1 ≤ m → m ≤ cutoff N ^ 8 →
    ∀ a : ℕ, |MaskSplit.gap D A (primes N) (table J) m a| ≤ 11*SliceTail.err N/m := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProfileSquares.asymptotics,hg.eventually (eventually_ge_atTop 192),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 8),
    SliceTail.overhead (C:=C+10) (by positivity)] with N h hl hll ho
  intro D A hs ht J hj m hm hm' a
  have hY := width_ge h.2.1 h.2.2.1
  have hp (p : ℕ) (h : p ∈ primes N) :
      p.Prime ∧ (p:ℝ) ≤ width N ∧ table J p ⊆ range p :=
    ⟨(Nat.mem_primesLE.mp h).2,(Nat.cast_le.mpr (Nat.mem_primesLE.mp h).1).trans
      (Nat.floor_le (zero_le_one.trans hY)),filter_subset _ _⟩
  have hL := zero_lt_one.trans_le h.2.1
  have hm₀ := Nat.cast_pos (α:=ℝ) |>.mpr hm
  have hx := depth_bound hl h.2.2.1 hm'
  have hx' : 1 ≤ (level N:ℝ) := by exact_mod_cast (positives h.2.2.1).1
  have hQ := hx.trans ((pow_le_pow_right₀ hx' (by decide : 6 ≤ 8)).trans (level_power h.1))
  have h₀ := MaskError.transfer hc h.2.1 hs ht hY hp (trunc N) m a hm hQ
  have hb : growth (primes N) (table J) ≤ (log N)^10 := by
    refine (AvoidSieve.weight _ _).trans ?_
    rw [← exp_log (pow_pos hL 10),Real.log_pow,exp_le_exp]
    push_cast
    unfold cost at hj
    linarith only [hj]
  have h₁ : (log N)^10 * ((N:ℝ)/m/2^trunc N) ≤ SliceTail.err N/m := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (saving h.2.1 hll)) (by positivity)).trans_eq ?_
    unfold SliceTail.err
    field_simp
  have h₂ := second hc h.1 h.2.1 hm hx ho
  have ht₀ : 0 ≤ tolerance C N := by unfold tolerance; positivity
  have hw := zero_le_one.trans hY
  refine h₀.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_)
  rw [mul_add]
  refine (add_le_add h₁ h₂).trans_eq ?_
  ring

end
end MaskTransfer
