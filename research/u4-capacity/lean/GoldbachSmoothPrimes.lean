import GoldbachSlabs

/-!
# Prime powers and the cost of changing a character to its primitive character
-/

namespace SmoothWindow
open Finset Filter Real GoldbachR581 TwistLevels PrimeTest RoundTests
  PrimeFamilies PrimeBand TruncatedProducts ResidueSwap SwapAveraging
open LixiangAnalyticNumberTheory.DirichletLFunctions
  LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
noncomputable section

def raw (x : ℝ) (p : ℕ) := log p * shift x (log p)

def w (N : ℕ) (x : ℝ) (p : ℕ) := if p ∈ block x then raw x p / L N else 0

variable {N q : ℕ} [NeZero q] {x : ℝ}

theorem range {p : ℕ} : raw x p ∈ Set.Icc 0 (log (p:ℝ)) :=
  ⟨mul_nonneg (log_natCast_nonneg _) (bounds _).1,
    mul_le_of_le_one_right (log_natCast_nonneg _) (bounds _).2⟩

theorem weight (hl : 1 ≤ L N) (hx : 1 ≤ x) (hu : 32*x ≤ N) (p : ℕ) :
    w N x p ∈ Set.Icc (0:ℝ) 1 := by
  unfold w
  split
  next hp =>
    obtain ⟨hh,ht,_⟩ := (PrimeTest.mem hx).mp hp
    exact ⟨div_nonneg range.1 (by linarith), (div_le_one (by linarith : 0 < L N)).mpr
      (range.2.trans (log_le_log (by linarith) (ht.trans hu)))⟩
  simp

omit [NeZero q] in
theorem powers (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) :
    ‖mangoldtSum χ (shift x) - weighted χ (block x) (raw x)‖ ≤
      2 * √(32*x) * log (32*x) := by
  let I := Ioc 0 ⌊32*x⌋₊
  let f (n : ℕ) := χ (n : ZMod q) * (Λ n : ℂ) * (shift x (log n) : ℂ)
  have hx' : 0 < x := by linarith
  have he : mangoldtSum χ (shift x) = ∑ n ∈ I, f n := by
    apply tsum_eq_sum
    intro n hn
    by_cases h : n=0
    · simp [h]
    have hz : shift x (log n) = 0 := by
      by_contra hh
      have ht := contributes hx' (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hh
      exact hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h,Nat.le_floor ht.2.le⟩)
    simp [hz]
  have ht : weighted χ (block x) (raw x) =
      ∑ p ∈ I, (if p.Prime then f p else 0) := by
    rw [← sum_filter]
    have sub : block x ⊆ I.filter Nat.Prime := by
      intro p hp
      obtain ⟨_,hh,hp'⟩ := (PrimeTest.mem hx).mp hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp'.pos,Nat.le_floor hh⟩,hp'⟩
    refine (sum_congr (s₁:=block x) (s₂:=block x) (g:=f) rfl ?_).trans (sum_subset sub ?_)
    · intro p hp
      have hh := ((PrimeTest.mem hx).mp hp).2.2
      simp only [raw,f,ArithmeticFunction.vonMangoldt_apply_prime hh,Complex.ofReal_mul]
      ring
    intro p hp hn
    have ha := (mem_filter.mp hp).2
    have hz : shift x (log p) = 0 := by
      by_contra hh
      obtain ⟨h₁,h₂⟩ := contributes hx' (Nat.cast_pos.mpr ha.pos) hh
      exact hn ((PrimeTest.mem hx).mpr ⟨h₁,h₂.le,ha⟩)
    simp [hz]
  rw [he,ht,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((le_abs_self _).trans
    (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ 32*x))))
  unfold Chebyshev.psi Chebyshev.theta
  rw [sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro n _
  by_cases hp : n.Prime
  · simp [hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h : shift x (log n) ∈ Set.Icc (0:ℝ) 1 := bounds _
  simp only [ite_eq_right hp,sub_zero,f,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,abs_of_nonneg h.1]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)
    h.2).trans (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _))

def excluded (q : ℕ) (S : Finset ℕ) := S.filter (fun p => ¬ p.Coprime q)

theorem losses {S : Finset ℕ} (hs : S ⊆ block x) (hx : 1 ≤ x) (hq : (q:ℝ) ≤ N) :
    ∑ p ∈ excluded q S, log p ≤ L N := by
  have hu : excluded q S ⊆ q.primeFactors := by
    intro p h
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    have hp := ((PrimeTest.mem hx).mp (hs hm)).2.2
    exact Nat.mem_primeFactors.mpr ⟨hp,of_not_not (mt hp.coprime_iff_not_dvd.mpr hn),NeZero.ne q⟩
  refine (sum_le_sum_of_subset_of_nonneg hu (fun p _ _ => log_natCast_nonneg p)).trans ?_
  have hv := good.factors q
  rw [← log_value hv]
  exact log_le_log (Nat.cast_pos.mpr hv.pos)
    ((Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q))).trans hq)

theorem reduce (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) (hq : (q:ℝ) ≤ N) :
    ‖weighted χ (block x) (raw x) - weighted χ.primitiveCharacter (block x) (raw x)‖ ≤ L N := by
  unfold weighted
  rw [← sum_sub_distrib]
  have hh := losses (S:=block x) (Subset.refl _) hx hq
  unfold excluded at hh
  rw [sum_filter] at hh
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hh)
  intro p _
  split
  next h =>
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p q).mp h),mul_zero,zero_sub,norm_neg,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg range.1]
    exact (mul_le_of_le_one_right range.1 (χ.primitiveCharacter.norm_le_one _)).trans range.2
  next h =>
    have hh' := χ.primitiveCharacter_apply_of_isCoprime
      (a:=(p:ℤ)) (Int.isCoprime_iff_nat_coprime.mpr (not_not.mp h))
    push_cast at hh'
    rw [hh',sub_self,norm_zero]

theorem divisor_count {S : Finset ℕ} (hs : S ⊆ block x) (hx : 1 ≤ x)
    (hl : 0 < L N) (hlog : L N ≤ 4*log x) (hq : (q:ℝ) ≤ N) :
    ‖test (1 : DirichletCharacter ℂ q) S - S.card‖ ≤ 4 := by
  have hm : ((excluded q S).card:ℝ) ≤ 4 := by
    have ht : ∑ _p ∈ excluded q S, L N ≤ ∑ p ∈ excluded q S, 4*log p := by
      apply sum_le_sum
      intro p hp
      have hh := ((PrimeTest.mem hx).mp (hs (mem_filter.mp hp).1)).1
      linarith [log_le_log (by linarith : 0 < x) hh.le]
    rw [sum_const,nsmul_eq_mul,← mul_sum] at ht
    exact le_of_mul_le_mul_right (by linarith only [ht,losses hs hx hq]) hl
  have hi (p : ℕ) : (1 : DirichletCharacter ℂ q) (p : ZMod q) =
      (1:ℂ) - (if ¬p.Coprime q then 1 else 0) := by
    by_cases h : ¬p.Coprime q
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p q).mp h),ite_eq_left h,sub_self]
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr (not_not.mp h)),
        ite_eq_right h,sub_zero]
  unfold test
  simp only [hi,sum_sub_distrib,Finset.sum_boole,sum_const,nsmul_eq_mul,mul_one,
    sub_right_comm _ _ (S.card:ℂ),sub_self,zero_sub,norm_neg,Complex.norm_natCast]
  exact hm

end
end SmoothWindow
