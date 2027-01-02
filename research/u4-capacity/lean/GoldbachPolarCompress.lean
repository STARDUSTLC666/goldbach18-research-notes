import GoldbachPolarClip
import GoldbachPolarVotes

/-!
# Compress a separating polynomial at a larger tolerance to a short list
-/

namespace PolarCompress
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix PolarWalk PolarApprox PolarLength PolarVotes

variable {N m : ℕ} {D U : Finset ℕ} {l T B : ℝ}

theorem both (hu : U ⊆ range N) {p g : ℕ → ℝ}
    (hl : 0 < l) (he : ∀ i < N, |p i - m * g i| ≤ 7*l*m) :
    |(∑ i ∈ U, p i) - m*(∑ i ∈ U, g i)| ≤ 7*N*l*m := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h₁ := sum_le_sum (s:=U) fun i hi => he i (mem_range.mp (hu hi))
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : (U.card:ℝ) ≤ N :=
    Nat.cast_le.mpr ((card_le_card hu).trans_eq (card_range _))
  exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq (by ring))

theorem compress (hn : 2 ≤ N) (hL : 1 ≤ log N) (hm : 0 < m)
    (hl : 0 < l) (ht : 2*l ≤ 1) (hq : log N ≤ l^2*m)
    (hB : 0 < B) (hbn : B ≤ N) (hg : T + 14*N*l ≤ B/2)
    (hd : ready N D) (hw : ¬Fractional N D B) : Short N D T m := by
  obtain ⟨a,hc,h,hh,hs⟩ := PolarClip.clamp hB hbn hd hw
  obtain ⟨b,s,hz,h₁,h₂,he⟩ := PolarApprox.votes hn hL hl ht hq hh a
  let p := sumAt b s
  let U := pool N D
  let A := chosen N U p
  have ha : Legal N (pool N D) A := PolarPrize.legal N U p
  have hu : A ⊆ range N := ha.1.trans (filter_subset _ _)
  have hv : D ⊆ range N := fun i hi => mem_range.mpr (hd.1 i hi).2
  have hD := (abs_le.mp (both (g:=fun i => a+h i) hv hl he)).1
  have hA := (abs_le.mp (both (g:=fun i => a+h i) hu hl he)).2
  have hj := mul_lt_mul_of_pos_left (hs A ha) (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  have hk := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) m)
  have hb : |(b:ℝ)| ≤ 3*N*m + 1 := by
    rw [hz]
    have hu := abs_le.mp hc
    have hl' := mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg (α:=ℝ) m)
    have hr' := mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg (α:=ℝ) m)
    exact abs_le.mpr ⟨by linarith only [hl',Int.lt_floor_add_one (m*a)],
      by linarith only [hr',Int.floor_le (m*a)]⟩
  refine ⟨b,s,hb,h₁,h₂,?_⟩
  rw [Reject,h₁,← gain]
  change (∑ i ∈ A, sumAt b s i) + m*T < _
  linarith only [hD,hA,hj,hk]

theorem small_tolerance (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, tolerance C N ≤ N := by
  have h := isLittleO_log_rpow_rpow_atTop C (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (h.tendsto_div_nhds_zero.eventually (gt_mem_nhds zero_lt_one)),
    eventually_gt_atTop 0] with N ht hn
  change log N ^ C / (N:ℝ) ^ (1/2:ℝ) < 1 at ht
  rw [← Real.sqrt_eq_rpow,div_lt_one (by positivity)] at ht
  exact (mul_le_mul_of_nonneg_left ht.le (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (Nat.cast_nonneg _))

theorem eventual {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, ready N D →
      ¬Fractional N D (tolerance (larger C k) N) →
        Short N D (tolerance C N) (lengthAt k N) := by
  filter_upwards [PolarLength.eventual hc k,small_tolerance (larger C k)] with N h hbn
  obtain ⟨hn,hL,hm,hl,ht,hq,hg⟩ := h
  have hy : 0 < N := by omega
  have hp := zero_lt_one.trans_le hL
  have hB : 0 < tolerance (larger C k) N := by unfold tolerance;positivity
  intro D hd hw
  exact compress hn hL hm hl ht hq hB hbn hg hd hw

end
end PolarCompress
