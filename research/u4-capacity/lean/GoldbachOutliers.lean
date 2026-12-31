import GoldbachWideRows
import GoldbachRowMoment

/-!
# Pay for the discarded elements with a higher divisor moment
-/

namespace PrimeOutliers
open Filter Finset Real PrimeTilt CleanRows DivisorMoments MaskCapacity
open scoped Classical
noncomputable section

theorem compare {N x k : ℕ} {B : ℝ} {b : ℕ → ℝ} (hb : bounded N B b)
    (hx : 0 < x) (hx' : x ≤ N) (hk : 3 * B ≤ k) :
    exp (size b x) ^ 2 ≤ tau x ^ k := by
  have ht : 0 < tau x := lt_of_lt_of_le (by positivity) (WindowIncidence.divisors hx)
  have h₁ : size b x ≤ (x.primeFactors.card:ℝ)*B := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p h => (hb p (Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors h).trans hx',Nat.prime_of_mem_primeFactors h⟩)).2
  have h₂ := mul_le_mul_of_nonneg_left (WindowIncidence.log_count hx)
    (Nat.cast_nonneg (α:=ℝ) k)
  unfold WindowIncidence.number at h₂
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp,Real.log_pow]
  norm_num
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) x.primeFactors.card)]

def power (k : ℕ) := 2 * ((2^k:ℕ)-1)

theorem second {N k : ℕ} {f : ℕ → ℝ}
    (hn : 1 ≤ N) (hl : 2 ≤ log N) (hf : ∀ x, 0 < x → x ≤ N → f x ^ 2 ≤ tau x ^ k) {R : Finset ℕ}
    (hr : ∀ n ∈ R, n < N) :
    ∑ n ∈ R, f (N-n) ^ 2 ≤ N * (log N)^power k := by
  have hh : ∑ n ∈ R, f (N-n) ^ 2 ≤ ∑ i ∈ Icc 1 N, tau i ^ k := by
    refine sum_le_sum_of_injOn (fun n => N-n) ?_ (image_subset_iff.mpr ?_)
      (fun n h => hf _ (Nat.sub_pos_of_lt (hr _ h)) (Nat.sub_le N n))
      (fun i _ _ => pow_nonneg (tau_pos i) _)
    · intro a ha d hd he
      have ha' := hr a ha
      have hd' := hr d hd
      change N-a = N-d at he
      omega
    · exact fun i hi => mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hr i hi),Nat.sub_le _ _⟩
  refine (hh.trans (moment_bound k N hn)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [power,pow_mul]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith) _

theorem remove {N k : ℕ} {f : ℕ → ℝ}
    (hn : 1 ≤ N) (hl : 2 ≤ log N) (hll : 1 ≤ log (log N)) (hf : ∀ x, 0 < x → x ≤ N → f x ^ 2 ≤ tau x ^ k) {R : Finset ℕ}
    (hr : ∀ n ∈ R, n < N) (hc : (R.card:ℝ) ≤ loss N / (log N)^power k) :
    ∑ n ∈ R, f (N-n) ≤ 4 * volume N := by
  have hp : 0 < log N := by linarith
  have ht := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℝ)) (fun n => f (N-n))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at ht
  have he : 0 ≤ loss N / (log N)^power k := by unfold loss; positivity
  have hs := ht.trans (mul_le_mul hc (second hn hl hf hr) (sum_nonneg fun _ _ => sq_nonneg _) he)
  have hbase : 0 ≤ base N := base_nonneg (by linarith)
  refine le_of_sq_le_sq (hs.trans ?_) (by unfold volume; positivity)
  unfold loss volume base
  field_simp
  nlinarith only [hll]

end
end PrimeOutliers
