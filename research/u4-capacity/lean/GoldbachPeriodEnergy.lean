import GoldbachPeriodBlocks

/-!
# A finite interval estimate for congruence blocks

In a complete period the off-diagonal terms vanish. The interval errors
cost at most twice the fourth power of the largest modulus times the energy.
-/

namespace PeriodEnergy
open Finset Real PeriodicSieve ProfileDivisors DivisorMoments PeriodAverage PeriodBlocks
open scoped Classical
noncomputable section

def family (Q : ℕ) := Icc 1 Q
def total (N Q : ℕ) (f : ℕ → ℝ) := ∑ d ∈ family Q, energy N f d
def together (N Q : ℕ) (f : ℕ → ℝ) (n : ℕ) := ∑ d ∈ family Q, block N f d n
def squares (N Q : ℕ) (f : ℕ → ℝ) (n : ℕ) := ∑ d ∈ family Q, (block N f d n)^2

theorem size (Q : ℕ) : (family Q).card = Q := by simp [family]

theorem pos (N : ℕ) (f : ℕ → ℝ) (d : ℕ) : 0 ≤ energy N f d := by
  unfold energy pair mean
  exact div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) (Nat.cast_nonneg _)

theorem point {d Q : ℕ} (hd : d ∈ family Q) (N : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    (block N f d n)^2 ≤ Q * energy N f d := by
  obtain ⟨hd',hQ⟩ := mem_Icc.mp hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ) (pos N f d))
  rw [energy,pair,mean,mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),
    ← block_period N f d (n % d) n (Nat.mod_modEq _ _),sq]
  exact single_le_sum (f:=fun a => block N f d a * block N f d a) (fun _ _ => mul_self_nonneg _)
    (mem_range.mpr (Nat.mod_lt _ hd'))

theorem cross {d e Q : ℕ} (hd : d ∈ family Q) (he : e ∈ family Q) (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, block N f d n * block N f e n) ≤
      (N:ℝ)*(if d = e then energy N f d else 0) +
        Q^3 * (energy N f d + energy N f e) := by
  have h (n : ℕ) : |block N f d n * block N f e n| ≤
      (Q:ℝ) * (energy N f d + energy N f e) := by
    have h₁ := point hd N f n
    have h₂ := point he N f n
    rw [abs_le,mul_add]
    constructor
    · nlinarith only [h₁,h₂,sq_nonneg (block N f d n + block N f e n),
        sq_nonneg (block N f d n),sq_nonneg (block N f e n)]
    nlinarith only [h₁,h₂,sq_nonneg (block N f d n - block N f e n),
      sq_nonneg (block N f d n),sq_nonneg (block N f e n)]
  obtain ⟨hd',hQ⟩ := mem_Icc.mp hd
  obtain ⟨he',hQ'⟩ := mem_Icc.mp he
  have hp := Nat.mul_pos hd' he'
  have hper : PeriodicAt (d*e) (fun n => block N f d n * block N f e n) :=
    fun a b h => congrArg₂ (· * ·) (block_period N f d a b (h.of_dvd (dvd_mul_right _ _)))
      (block_period N f e a b (h.of_dvd (dvd_mul_left _ _)))
  refine (mean_bound hp hper h N).trans (add_le_add ?_ ?_)
  · exact (congrArg (fun x : ℝ => (N:ℝ)*x)
      (diagonal hp hd' he' (dvd_mul_right _ _) (dvd_mul_left _ _) N f)).le
  have hq : ((d*e:ℕ):ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast (Nat.mul_le_mul hQ hQ').trans_eq (sq _).symm
  exact (mul_le_mul_of_nonneg_right hq (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (pos N f d) (pos N f e)))).trans_eq (by ring)

theorem joint (N Q : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range N, (together N Q f n)^2) ≤
      (N + 2*(Q:ℝ)^4) * total N Q f := by
  have he : (∑ n ∈ range N, (together N Q f n)^2) =
      ∑ d ∈ family Q, ∑ e ∈ family Q, ∑ n ∈ range N, block N f d n * block N f e n := by
    unfold together
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine (sum_le_sum fun d hd => sum_le_sum fun e he' => cross hd he' N f).trans_eq ?_
  have h (d : ℕ) (hd : d ∈ family Q) :
      (∑ e ∈ family Q, ((N:ℝ)*(if d = e then energy N f d else 0) +
        Q^3 * (energy N f d + energy N f e))) =
      N * energy N f d + Q^3 * (Q * energy N f d + total N Q f) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,size]
    simp [hd,total]
  rw [sum_congr rfl h,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,size]
  unfold total
  ring

theorem separate {N Q : ℕ} (hq : (Q:ℝ)^4 ≤ N) (f : ℕ → ℝ) :
    (∑ n ∈ range N, squares N Q f n) ≤ 3 * N * total N Q f := by
  unfold squares total
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun d hd => ?_
  simp_rw [sq]
  have hh := cross hd hd N f
  rw [ite_eq_left rfl] at hh
  have hr : (1:ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hd).1.trans (mem_Icc.mp hd).2
  have hq' := (pow_le_pow_right₀ hr (by decide : 3 ≤ 4)).trans hq
  linarith only [hh,mul_le_mul_of_nonneg_right hq' (pos N f d)]

end
end PeriodEnergy
