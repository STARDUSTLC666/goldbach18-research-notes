import GoldbachPeriodEnergy

/-!
# A simultaneous exceptional set for all progressions of controlled divisor count

The same exceptional set applies to every modulus in range. The weights can
be any real function on the initial interval.
-/

namespace PeriodMax
open Finset Real PeriodicSieve ProfileDivisors DivisorMoments PeriodAverage PeriodBlocks PeriodEnergy
open scoped Classical
noncomputable section

def large (N Q : ℕ) (f : ℕ → ℝ) (T t : ℝ) :=
  (range N).filter fun n => t^2 ≤ T * squares N Q f n

theorem dual {N Q : ℕ} (hq : (Q:ℝ)^4 ≤ N) (f : ℕ → ℝ) :
    total N Q f ≤ 3 * N * ∑ n ∈ range N, (f n)^2 := by
  have he : 0 ≤ total N Q f := sum_nonneg fun _ _ => pos _ _ _
  have hh : total N Q f = ∑ n ∈ range N, f n * together N Q f n := by
    unfold together total
    simp_rw [mul_sum]
    rw [sum_comm (s:=range N)]
    exact sum_congr rfl fun d hd => exact_energy (mem_Icc.mp hd).1 N f
  have hu := sum_mul_sq_le_sq_mul_sq (range N) f (together N Q f)
  rw [← hh,sq] at hu
  have hb := (joint N Q f).trans (mul_le_mul_of_nonneg_right
    (show (N:ℝ) + 2*(Q:ℝ)^4 ≤ 3 * N by linarith) he)
  rcases he.eq_or_lt with he'|he'
  · rw [← he']; positivity
  apply le_of_mul_le_mul_right _ he'
  exact hu.trans ((mul_le_mul_of_nonneg_left hb (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
    (by ring))

theorem weak {N Q : ℕ} (hq : (Q:ℝ)^4 ≤ N) (f : ℕ → ℝ) {T : ℝ} (ht : 0 ≤ T) (t : ℝ) :
    ((large N Q f T t).card:ℝ) * t^2 ≤
      9 * T * (N:ℝ)^2 * ∑ n ∈ range N, (f n)^2 := by
  have h : ∑ n ∈ large N Q f T t, squares N Q f n ≤ 3 * N * total N Q f :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)).trans (separate hq f)
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (fun n hn => (mem_filter.mp hn).2)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (dual hq f) (by positivity))) ht).trans_eq (by ring)

theorem outside {N Q q n : ℕ} {T t : ℝ} {f : ℕ → ℝ}
    (hn : n < N) (h : n ∉ large N Q f T t)
    (hq : 0 < q) (hq' : q ≤ Q) (ht : tau q ≤ T) :
    raw N f q n < t ∨ t < 0 := by
  have hs : T * squares N Q f n < t^2 :=
    lt_of_not_ge fun h' => h (mem_filter.mpr ⟨mem_range.mpr hn,h'⟩)
  have hd : q.divisors ⊆ family Q := fun j hj => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hj,(Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hj)).trans hq'⟩
  have h₁ := sum_mul_sq_le_sq_mul_sq q.divisors (fun _ => (1:ℝ)) (fun d => block N f d n)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_block N f hq] at h₁
  have h₂ : raw N f q n ^ 2 < t^2 := lt_of_le_of_lt (h₁.trans
    (mul_le_mul ht (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _) ((tau_pos _).trans ht))) hs
  exact or_iff_not_imp_right.mpr fun hneg => by nlinarith [not_lt.mp hneg]

end
end PeriodMax
