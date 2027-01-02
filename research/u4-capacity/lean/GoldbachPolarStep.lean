import GoldbachQuotaFinal

/-!
# Exchange moves that preserve the total number of positions
-/

namespace PolarStep
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section


def Valid (N : ℕ) (U : Finset ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
    ∀ i ∈ U, ∀ j ∈ U, i+j=N → x i + x j ≤ 1

def weight (U : Finset ℕ) (x : ℕ → ℝ) := ∑ i ∈ U, x i
def testSum (U : Finset ℕ) (x f : ℕ → ℝ) := ∑ i ∈ U, x i * f i
def variance (U : Finset ℕ) (x : ℕ → ℝ) := ∑ i ∈ U, x i * (1 - x i)
def loose (U : Finset ℕ) (x : ℕ → ℝ) := U.filter (fun i => 0 < x i ∧ x i < 1)
def step (x : ℕ → ℝ) (i j : ℕ) (d : ℝ) (k : ℕ) :=
  if k = i then x i + d else if k = j then x j - d else x k

variable {N i j : ℕ} {U : Finset ℕ} {x : ℕ → ℝ}

theorem change (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (g : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (d : ℝ) :
    ∑ k ∈ U, g k (step x i j d k) =
    (∑ k ∈ U, g k (x k)) + (g i (x i + d) - g i (x i)) + (g j (x j - d) - g j (x j)) := by
  have h (k : ℕ) : g k (step x i j d k) =
      g k (x k) + (if k=i then g i (x i+d) - g i (x i) else 0) +
        (if k=j then g j (x j-d) - g j (x j) else 0) := by
    by_cases a : k=i
    · subst k; simp [step,hne]
    by_cases b : k=j
    · subst k; simp [step,a]
    simp [step,a,b]
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib]
  simp [hi,hj]

theorem preserve (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (x : ℕ → ℝ) (d : ℝ) : weight U (step x i j d) = weight U x := by
  unfold weight
  rw [change hi hj hne (fun _ t => t)]
  ring

theorem linear (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (x f : ℕ → ℝ) (d : ℝ) :
    testSum U (step x i j d) f = testSum U x f + d * (f i - f j) := by
  unfold testSum
  rw [change hi hj hne (fun k t => t * f k)]
  ring

theorem quadratic (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (x : ℕ → ℝ) (d : ℝ) :
    variance U (step x i j d) = variance U x + 2*d*(x j - x i) - 2*d^2 := by
  unfold variance
  rw [change hi hj hne (fun _ t => t*(1-t))]
  ring

theorem vary_le (h : Valid N U x) : variance U x ≤ weight U x := by
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (h.1 i).1 (sub_le_self _ (h.1 i).1)

end
end PolarStep
