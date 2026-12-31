import GoldbachOutliers

/-!
# A uniform exponential moment on both sides of a U4 swap

The function b may be chosen separately for each N and swap. There is no
coverage condition and no exceptional set in the conclusion.
-/

namespace SwapMoment
open Filter Finset Real PrimeTilt CleanRows ProfileDivisors WideRows MaskCapacity
  SwapAveraging CharacterTransfer
open scoped Classical
noncomputable section

theorem mean_nonneg {N : ℕ} {B : ℝ} {b : ℕ → ℝ} (hb : bounded N B b) :
    0 ≤ mean N b := by
  refine sum_nonneg fun p hp => div_nonneg (sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (hb p hp).1)) (sub_nonneg.mpr ?_)
  exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le

theorem volume_pos {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    0 < volume N := by
  have h := zero_lt_one.trans_le hl
  have h' := zero_lt_one.trans_le hll
  unfold volume base
  positivity

theorem below {N n : ℕ} {D A : Finset ℕ} (hs : Shape N D A) (h : n ∈ D ∪ A) :
    n < N := (mem_union.mp h).elim (fun hd => (hs.1 _ hd).2) (fun ha => (hs.2.1 _ ha).2.1)

theorem full {C B : ℝ} (hc : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : ℕ → ℝ, bounded N B b →
      ∑ n ∈ D ∪ A, exp (size b (N-n)) ≤ K * volume N * exp (mean N b) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3*B)
  obtain ⟨K,hK,h⟩ := RowMoment.moment B hB
  let t := PrimeOutliers.power k
  let W := wider C t
  have hp : 0 < CleanRows.constant W := positive (by unfold W wider; positivity)
  refine ⟨4 + K * CleanRows.constant W,by positivity,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [clean hc t,ProfileSquares.asymptotics,
    hg.eventually (eventually_ge_atTop 2)] with N hu hn hl
  intro he D A hs ht b hb
  let V := keep W N D A
  have hv : V ⊆ D ∪ A := CleanRows.subset _ _ _ _
  change 2 ≤ Real.log N at hl
  have hL := zero_lt_one.trans_le hn.2.1
  have hvp := volume_pos hn.1 hn.2.1 hn.2.2.1
  obtain ⟨hr,hw⟩ := hu he D A hs ht
  have h₁ := PrimeOutliers.remove (f:=fun x => exp (size b x)) hn.1 hl hn.2.2.1
    (fun _ hx hx' => PrimeOutliers.compare hb hx hx' hk.le)
    (R:=(D ∪ A) \ V) (fun _ h' => below hs (Finset.mem_sdiff.mp h').1) hr
  have h₂ := h N hL (positives hn.2.2.1).1 V (fun _ h' => below hs (hv h'))
    (CleanRows.constant W * volume N) (by positivity) (fun m hm => hw m (Icc_subset_Icc_right (PrimePrefix.short_le N) hm)) b hb
  have h₃ := le_mul_of_one_le_right (show 0 ≤ 4 * volume N by positivity)
    (Real.one_le_exp_iff.mpr (mean_nonneg hb))
  rw [← sum_sdiff hv]
  exact (add_le_add (h₁.trans h₃) h₂).trans_eq (by ring)

def above (N : ℕ) (S : Finset ℕ) (b : ℕ → ℝ) (u : ℝ) :=
  S.filter fun n => mean N b + u ≤ size b (N-n)

theorem tail {C B : ℝ} (hc : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ b : ℕ → ℝ, bounded N B b → ∀ u : ℝ,
      ((above N (D ∪ A) b u).card:ℝ) * exp u ≤ K * volume N := by
  obtain ⟨K,hK,h⟩ := full hc hB
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with N hu
  intro he D A hs ht b hb u
  let S := above N (D ∪ A) b u
  have hl : ∑ _n ∈ S, exp (mean N b + u) ≤ ∑ n ∈ D ∪ A, exp (size b (N-n)) :=
    (sum_le_sum fun n hn => Real.exp_le_exp.mpr (mem_filter.mp hn).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le))
  rw [sum_const,nsmul_eq_mul,Real.exp_add,mul_comm (exp (mean N b)),← mul_assoc] at hl
  exact le_of_mul_le_mul_right (hl.trans (hu he D A hs ht b hb)) (exp_pos _)

end
end SwapMoment
