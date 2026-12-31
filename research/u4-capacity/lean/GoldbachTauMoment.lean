import GoldbachTauError
import GoldbachPrimeCount

/-!
# All nonnegative fixed moments of the divisor count of reflected integers
-/

namespace TauMoment
open Filter Finset Real SwapAveraging CharacterTransfer CleanRows MaskCapacity
  ProfileDivisors WideRows PrimeCount TauPowers DivisorMoments
open scoped Classical
noncomputable section

theorem assemble {C s : ℝ} (hc : 0 ≤ C) (hs : 0 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∑ n ∈ D ∪ A, mass s (N-n) ≤ K * volume N * exp (PrimeTilt.mean N (fun _ => s*log 2)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*s)
  obtain ⟨K,hK,h⟩ := TauPowers.main hs hk.le
  let a := PrimeOutliers.power k
  let W := wider C a
  have hp : 0 < CleanRows.constant W := positive (by unfold W wider; positivity)
  refine ⟨8 + K * CleanRows.constant W,by positivity,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [clean hc a,ProfileSquares.asymptotics,TauError.limit_bound a,
    hg.eventually (eventually_ge_atTop 2)] with N hu hn hb hl
  intro he D A hshape ht
  let V := keep W N D A
  have hv : V ⊆ D ∪ A := CleanRows.subset _ _ _ _
  change 2 ≤ Real.log N at hl
  have hL := zero_lt_one.trans_le hn.2.1
  have hvp := SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1
  have hm (n : ℕ) (h' : n ∈ V) : n < N := SwapMoment.below hshape (hv h')
  obtain ⟨hr,hw⟩ := hu he D A hshape ht
  have h₁ := TauError.remove hn.1 hl hn.2.2.1 hk.le
    (R:=(D ∪ A) \ V) (fun _ h' => SwapMoment.below hshape (Finset.mem_sdiff.mp h').1) hr
  let T := TauError.limit a N
  have h₂ := TauError.remove hn.1 hl hn.2.2.1 hk.le
    (R:=V \ small N T V) (fun _ h' => hm _ (Finset.mem_sdiff.mp h').1)
    (TauError.discard hn.1 hL hm hb.2.1 hb.2.2)
  have h₃ := h N hL (positives hn.2.2.1).1 V hm
    (CleanRows.constant W * volume N) (by positivity) hw T hb.1
  have hp' : 0 ≤ s*log 2 := mul_nonneg hs (Real.log_nonneg (by norm_num))
  have h₄ := le_mul_of_one_le_right (show 0 ≤ 8 * volume N by positivity)
    (Real.one_le_exp_iff.mpr (SwapMoment.mean_nonneg
      (N:=N) (B:=s*log 2) (b:=fun _ => s*log 2) (fun _ _ => ⟨hp',le_rfl⟩)))
  rw [← sum_sdiff hv,← sum_sdiff (show small N T V ⊆ V from filter_subset _ _),← add_assoc]
  have hi := ((add_le_add h₁ h₂).trans_eq (by ring : 4*volume N + 4*volume N = 8*volume N)).trans h₄
  exact (add_le_add hi h₃).trans_eq (by ring)

theorem full {C s : ℝ} (hc : 0 ≤ C) (hs : 0 ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∑ n ∈ D ∪ A, tau (N-n) ^ s ≤ K * base N * exp ((2:ℝ)^s * ell N) := by
  obtain ⟨K,hK,h⟩ := assemble hc hs
  let t := (2:ℝ)^s
  let R := (t-1)*(log 32+1)
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) hs
  refine ⟨K * exp R,by positivity,?_⟩
  filter_upwards [h,PrimeCount.harmonic,ProfileSquares.asymptotics] with N hu hh hn
  intro he D A hshape htst
  have hL := zero_lt_one.trans_le hn.2.1
  have hv := SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1
  have ht' : exp (s*log 2) = t := by
    rw [mul_comm,← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have hm : PrimeTilt.mean N (fun _ => s*log 2) ≤ (t-1)*ell N + R := by
    simp only [PrimeTilt.mean,ht',div_eq_mul_inv,← mul_sum]
    exact (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht)).trans_eq (by unfold R; ring)
  have heq : ∑ n ∈ D ∪ A, tau (N-n) ^ s = ∑ n ∈ D ∪ A, mass s (N-n) := by
    refine sum_congr rfl fun n h₁ => ?_
    have hp := zero_lt_one.trans_le (lower (Nat.sub_pos_of_lt (SwapMoment.below hshape h₁)))
    rw [Real.rpow_def_of_pos hp,mul_comm,mass]
  rw [heq]
  refine (hu he D A hshape htst).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm)
    (by positivity : 0 ≤ K * volume N)).trans_eq ?_)
  have hel : exp (ell N) = log N := Real.exp_log hL
  rw [volume,← hel,show (t-1)*ell N+R = t*ell N-ell N+R by ring,
    Real.exp_add,Real.exp_sub]
  unfold t
  field_simp

end
end TauMoment
