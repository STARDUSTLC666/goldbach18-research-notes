import GoldbachLogBudget
import GoldbachEulerCover

/-!
# Recover a bounded additive function on all distinct prime factors

A logarithmic adjustment depending on the number of omitted primes suffices.
The extra cost of this adjustment is bounded independently of that number.
-/

namespace PrimeTilt
open Finset Real Filter LogBudget PrimeFamilies ProfileDivisors EulerCover TruncatedProducts
open scoped Classical
noncomputable section

def size (b : ℕ → ℝ) (x : ℕ) := ∑ p ∈ x.primeFactors, b p
def mean (N : ℕ) (b : ℕ → ℝ) :=
  ∑ p ∈ N.primesLE, (exp (b p) - 1) / ((p:ℝ)-1)
def span (B : ℝ) := 32*(B+1)
def factor (B : ℝ) (N j : ℕ) (b : ℕ → ℝ) (p : ℕ) :=
  exp (b p + span B * ratio N j p) - 1
def fee (M B : ℝ) := exp (B + span B) * span B * M
def bounded (N : ℕ) (B : ℝ) (b : ℕ → ℝ) := ∀ p ∈ N.primesLE, b p ∈ Set.Icc (0:ℝ) B

theorem factor_pos {N : ℕ} {B : ℝ} {b : ℕ → ℝ} (hl : 0 < Real.log N)
    (hB : 0 ≤ B) (hb : bounded N B b) (j : ℕ) (p : ℕ) (hp : p ∈ N.primesLE) :
    0 ≤ factor B N j b p := by
  rw [factor,sub_nonneg,Real.one_le_exp_iff]
  exact add_nonneg (hb _ hp).1 (mul_nonneg (by unfold span; positivity) (limits hl _ _).1)

theorem increase {u v H : ℝ} (hv : 0 ≤ v) (hh : u + v ≤ H) :
    exp (u+v) - 1 ≤ exp u - 1 + exp H * v := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v)) (exp_pos (u+v)).le
  rw [← Real.exp_add,add_neg_cancel_right] at h
  linarith only [h,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hh) hv]

theorem bill :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 0 < Real.log N → ∀ B : ℝ, 0 ≤ B →
    ∀ b : ℕ → ℝ, bounded N B b → ∀ j : ℕ,
    cost N (EulerCover.row N (factor B N j b)) ≤ exp (mean N b + fee M B) := by
  obtain ⟨M,hm,h⟩ := uniform
  refine ⟨M,hm,fun N hl B hB b hb j =>
    (EulerCover.bound (factor_pos hl hB hb j)).trans (Real.exp_le_exp.mpr ?_)⟩
  have hs : 0 ≤ span B := by unfold span; positivity
  have hp := mul_le_mul_of_nonneg_left (h N hl j)
    (show 0 ≤ exp (B + span B) * span B by positivity)
  refine le_trans ?_ (add_le_add_right hp (mean N b))
  rw [mean,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p hₚ => ?_
  obtain ⟨hv,ht⟩ := limits hl j p
  have hn : 0 ≤ (p:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primesLE.mp hₚ).2.one_le)
  have hi := increase (mul_nonneg hs hv) (add_le_add (hb _ hₚ).2 (mul_le_of_le_one_right hs ht))
  refine (div_le_div_of_nonneg_right hi hn).trans_eq ?_
  ring

theorem witness {N x : ℕ} {B : ℝ} {b : ℕ → ℝ} (hl : 0 < Real.log N)
    (hX : 1 ≤ level N) (hB : 0 ≤ B) (hb : bounded N B b) (hx : 0 < x) (hx' : x ≤ N) :
    ∃ j ∈ range (N+2), exp (size b x + j - span B) ≤
      ∑ m ∈ rows N, if m ∣ x then EulerCover.row N (factor B N j b) m else 0 := by
  obtain ⟨T,ht,hle,hj,hp,hw⟩ := PrimePrefix.select hx hx' hX
  let R := x.primeFactors \ T
  let j := R.card
  refine ⟨j,hj,le_trans ?_ (EulerCover.recover hx' ht hle (factor_pos hl hB hb j))⟩
  change (j:ℝ) * (Real.log N / 32) ≤ j * Real.log (value T) + Real.log N at hw
  have hv : (j:ℝ)*(B+1) ≤ span B * ((j:ℝ) * Real.log (value T) / Real.log N) + span B := by
    unfold span
    field_simp
    linarith only [hw]
  have hu : ∑ p ∈ R, b p ≤ (j:ℝ)*B := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p h => (hb p ?_).2
    have hd := (Finset.mem_sdiff.mp h).1
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hd).trans hx',
      Nat.prime_of_mem_primeFactors hd⟩
  have hratio : ∑ p ∈ T, ratio N j p = (j:ℝ) * Real.log (value T) / Real.log N := by
    rw [log_value ((good.factors x).sub ht),mul_sum,sum_div]
    exact sum_congr rfl fun p h => ite_eq_left (hp p h)
  have he : ∑ p ∈ R, b p + ∑ p ∈ T, b p = size b x := sum_sdiff ht
  simp only [factor,add_sub_cancel]
  rw [← Real.exp_sum,Real.exp_le_exp,sum_add_distrib,← mul_sum,hratio]
  linarith only [hv,hu,he]

end
end PrimeTilt
