import GoldbachFullMoment

/-!
# A bound in terms of empirical frequencies on an arbitrary subset

The weights may be selected after seeing the subset. The exponential moment
controls the sum of the scores over all primes without a factor counting the
number of choices of weights.
-/

namespace Empirical
open Filter Finset Real SwapAveraging CharacterTransfer PrimeTilt CleanRows MaskCapacity
  PairedAsymptotic
open scoped Classical
noncomputable section

def freq (N : ℕ) (U : Finset ℕ) (p : ℕ) : ℝ :=
  ((U.filter fun n => p ∈ (N-n).primeFactors).card:ℝ) / U.card

def localScore (p : ℕ) (r z : ℝ) : ℝ := r * z - (exp z - 1) / ((p:ℝ)-1)

def score (N : ℕ) (U : Finset ℕ) (b : ℕ → ℝ) :=
  ∑ p ∈ N.primesLE, localScore p (freq N U p) (b p)

theorem total (N : ℕ) (U : Finset ℕ) (b : ℕ → ℝ) (hu : U.Nonempty) :
    (U.card:ℝ) * (score N U b + mean N b) = ∑ n ∈ U, size b (N-n) := by
  have hcard : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
  have h (n : ℕ) : size b (N-n) =
      ∑ p ∈ N.primesLE, if p ∈ (N-n).primeFactors then b p else 0 := by
    have hsub : (N-n).primeFactors ⊆ N.primesLE := fun _ hp => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hp).trans (Nat.sub_le N n),Nat.prime_of_mem_primeFactors hp⟩
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
    rfl
  simp_rw [h]
  rw [sum_comm,score,mean,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [localScore,sub_add_cancel,freq,← sum_filter,sum_const,nsmul_eq_mul]
  field_simp

theorem tangent (U : Finset ℕ) (f : ℕ → ℝ) {x : ℝ}
    (hx : (U.card:ℝ)*x = ∑ n ∈ U, f n) :
    (U.card:ℝ) * exp x ≤ ∑ n ∈ U, exp (f n) := by
  have h (n : ℕ) (_ : n ∈ U) : (f n - x + 1)*exp x ≤ exp (f n) := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos x).le).trans_eq ?_
    rw [← Real.exp_add,sub_add_cancel]
  have hh := sum_le_sum h
  simpa only [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hx,
    sub_self,zero_add,mul_one] using hh

theorem adaptive {C B : ℝ} (hc : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U ⊆ D ∪ A, ∀ b : ℕ → ℝ, bounded N B b →
      (U.card:ℝ) * exp (score N U b) ≤ K * volume N := by
  obtain ⟨K,hK,h⟩ := SwapMoment.full hc hB
  refine ⟨K,hK,?_⟩
  filter_upwards [h,ProfileSquares.asymptotics] with N hm hn
  intro he D A hs ht U hu b hb
  rcases U.eq_empty_or_nonempty with rfl|hne
  · rw [card_empty,Nat.cast_zero,zero_mul]
    exact (mul_pos hK (SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1)).le
  have h₁ := tangent U (fun n => size b (N-n)) (total N U b hne)
  have h₂ := h₁.trans ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
    (exp_pos _).le)).trans (hm he D A hs ht b hb))
  rw [Real.exp_add,← mul_assoc] at h₂
  exact le_of_mul_le_mul_right h₂ (exp_pos _)

theorem sharp {C B : ℝ} (hc : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ U ⊆ D ∪ A, ∀ b : ℕ → ℝ, bounded N B b →
      log (log N) - log (log (log N)) ≤ score N U b → (U.card:ℝ) ≤ K * scale N := by
  obtain ⟨K,hK,h⟩ := adaptive hc hB
  refine ⟨K,hK,?_⟩
  filter_upwards [h,ProfileSquares.asymptotics] with N hm hn
  intro he D A hs ht U hu b hb hscore
  have h₁ := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hscore)
    (Nat.cast_nonneg (α:=ℝ) U.card)).trans (hm he D A hs ht U hu b hb)
  have hp := zero_lt_one.trans_le hn.2.1
  have hq := zero_lt_one.trans_le hn.2.2.1
  rw [Real.exp_sub,Real.exp_log hp,Real.exp_log hq,volume] at h₁
  rw [← base_scale]
  field_simp at h₁
  linarith only [h₁]

end
end Empirical
