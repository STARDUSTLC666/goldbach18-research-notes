import GoldbachJointCost

/-!
# Separate the common primes from the products of distinct primes
-/

namespace CrossCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats
open scoped Classical
noncomputable section

theorem one {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : x < p) : x ≤ 2*(p.totient:ℝ) := by
  rw [Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  linarith [show (2:ℝ) ≤ p by exact_mod_cast hp.two_le]

theorem cell {p r : ℕ} (hp : p.Prime) (hr : r.Prime) {x : ℝ}
    (hx : 0 < x) (hp' : x < p) (hr' : x < r) :
    x^2 * (ones p * ones r / ((Nat.lcm p r).totient:ℝ)) ≤
      4 + if r = p then 2*x else 0 := by
  have hu := one hp hp'
  have hv := one hr hr'
  have ht : 0 < (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have ht' : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr.pos
  unfold ones
  rw [one_mul,mul_one_div]
  split
  next h =>
    subst r
    rw [Nat.lcm_self,div_le_iff₀ ht]
    linarith only [ht,mul_le_mul_of_nonneg_left hu hx.le]
  next h =>
    have hc := hp.coprime_iff_not_dvd.mpr (fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd).symm)
    rw [hc.lcm_eq_mul,Nat.totient_mul hc,Nat.cast_mul,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hu hv hx.le (by positivity)]

theorem overlap {N : ℕ} {P Q : Finset ℕ} (hl : 0 < L N)
    (hp : band N (L N) P) (hq : band N (L N) Q) :
    L N^2 * joint P Q ones ones ≤
      4*(P.card:ℝ)*Q.card + 2*L N*(P ∩ Q).card := by
  unfold joint
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, ∑ r ∈ Q, ((4:ℝ) + if r = p then 2*L N else 0) := by
      refine sum_le_sum fun p hp' => ?_
      rw [mul_sum]
      exact sum_le_sum fun r hr' => cell (hp p hp').1 (hq r hr').1 hl
        (hp p hp').2.2.1 (hq r hr').2.2.1
    _ = _ := by
      simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
      rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
      ring

theorem valid :
    ∀ᶠ N : ℕ in atTop, ∀ P Q : Finset ℕ, band N (L N) P → band N (L N) Q →
      P ⊆ rows N ∧ fits N P Q := by
  filter_upwards [ClassParameters.levels,grow.eventually (eventually_ge_atTop 1024)] with N h hl
  intro P Q hp hq
  have hx : (32*L N)^2 ≤ (level N:ℝ) := by
    have hh : 1 ≤ L N := by linarith
    have hu := pow_le_pow_right₀ hh (by decide : 3 ≤ 5)
    refine le_trans ?_ (hu.trans h.2.2.1)
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (L N))]
  constructor
  · intro p hh
    refine mem_Icc.mpr ⟨(hp p hh).1.pos,Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    exact (hp p hh).2.2.2.trans ((le_self_pow₀ (by linarith : 1 ≤ 32*L N) (by decide)).trans hx)
  intro p hh r hr
  have ha := hp p hh
  have hb := hq r hr
  refine mem_Icc.mpr ⟨Nat.lcm_pos ha.1.pos hb.1.pos,?_⟩
  refine (Nat.le_of_dvd (Nat.mul_pos ha.1.pos hb.1.pos)
    (Nat.lcm_dvd (dvd_mul_right p r) (dvd_mul_left r p))).trans (Nat.cast_le (α:=ℝ) |>.mp ?_)
  rw [Nat.cast_mul]
  exact (mul_le_mul ha.2.2.2 hb.2.2.2 (by positivity) (by linarith)).trans (by rwa [← sq])

theorem pair_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ P Q : Finset ℕ, band N (L N) P → band N (L N) Q →
        TagCover.covers N P D → TagCover.covers N Q A →
        ∀ K H : ℝ, (P.card:ℝ)*Q.card ≤ K*L N*ell N → ((P ∩ Q).card:ℝ) ≤ H*ell N →
          (D.card:ℝ) ≤ (32*coeff (C+259)*(4*K+2*H)+4)*scale N := by
  filter_upwards [CrossCover.sharp hc,valid,grow.eventually (eventually_gt_atTop 0)] with N h hu hl
  intro he D A hs ht P Q hp hq hd ha K H hk hh
  obtain ⟨hp',hf⟩ := hu P Q hp hq
  refine h he D A hs ht P Q hp' hf ones ones (by simp [ones]) (by simp [ones])
    (covered hd) (covered ha) _ ?_
  change L N * joint P Q ones ones ≤ (4*K+2*H)*ell N
  apply le_of_mul_le_mul_left _ hl
  linarith only [overlap hl hp hq,hk,mul_le_mul_of_nonneg_left hh hl.le]

end
end CrossCover
