import GoldbachWaveExact

/-!
# Exact quadratic and cubic Fejer identities on the common subfamily
-/

namespace WaveGram
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WavePrune WaveExact ArcKernel OrbitOdd

variable {q J H : ℕ} [NeZero q] {S : Finset ℕ} {z : ℂ}

def cell (q : ℕ) [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) (i j : ℕ) :=
  ∑ χ ∈ oddSet q, (conj (tag χ z ^ i) * tag χ z ^ j).re * mass S a χ

theorem forward (h : Clean q J S) (ho : Odd q) (hz : ‖z‖ = 1) (a : ℕ → ℂ)
    {i j : ℕ} (hl : i ≤ j) (hj : j ≤ J) :
    cell q S a z i j = if i=j then mainTerm q S a else 0 := by
  have he : cell q S a z i j = (conj z ^ (j-i) *
      ∑ χ ∈ oddSet q, χ (2:ZMod q)^(j-i)*(mass S a χ:ℂ)).re := by
    rw [cell,mul_sum,Complex.re_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [ArcGram.cancel (norm_tag ho χ hz) hl,tag,mul_pow,← mul_assoc]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [he,vanish h a ((Nat.sub_le _ _).trans hj)]
  by_cases ht : i=j
  · simp [ht]
  simp [ht,show j-i ≠ 0 by omega]

theorem exact_cell (h : Clean q J S) (ho : Odd q) (hz : ‖z‖ = 1) (a : ℕ → ℂ)
    {i j : ℕ} (hi : i ≤ J) (hj : j ≤ J) :
    cell q S a z i j = if i=j then mainTerm q S a else 0 := by
  rcases le_total i j with hl|hl
  · exact forward h ho hz a hl hj
  have hv : cell q S a z i j = cell q S a z j i := by
    refine sum_congr rfl fun χ _ => ?_
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [hv,forward h ho hz a hl hi]
  simp only [@eq_comm ℕ i j]

theorem quadratic (h : Clean q J S) (ho : Odd q) (hz : ‖z‖ = 1) (a : ℕ → ℂ) (hl : H ≤ J) :
    ∑ χ ∈ oddSet q, ‖ArcKernel.kernel H (tag χ z)‖^2*mass S a χ =
      H*mainTerm q S a := by
  simp_rw [ArcGram.square,sum_mul]
  rw [sum_comm]
  have hi (i : ℕ) (hi : i ∈ range H) :
      ∑ j ∈ range H, cell q S a z i j = mainTerm q S a := by
    rw [sum_congr rfl fun j hj => exact_cell h ho hz a
      ((mem_range.mp hi).le.trans hl) ((mem_range.mp hj).le.trans hl)]
    simp [hi]
  refine Eq.trans (b:=∑ _i ∈ range H, mainTerm q S a)
    (sum_congr rfl fun i hi' => ?_) (by simp)
  rw [sum_comm]
  exact hi i hi'

theorem cubic (h : Clean q J S) (ho : Odd q) (hz : ‖z‖ = 1) (a : ℕ → ℂ) (hl : 2*H ≤ J) :
    ∑ χ ∈ oddSet q, ArcTriple.weight H (tag χ z)*mass S a χ =
      (H:ℝ)^2*mainTerm q S a := by
  have hi (i : ℕ) (hi : i ∈ range H) (j : ℕ) (hj : j ∈ range H) :
      ∑ k ∈ range (2*H), cell q S a z k (i+j) = mainTerm q S a := by
    have hm : i+j ∈ range (2*H) := by simp only [mem_range] at *;omega
    rw [sum_congr rfl fun k hk => exact_cell h ho hz a
      ((mem_range.mp hk).le.trans hl) ((mem_range.mp hm).le.trans hl)]
    simp [hm]
  simp_rw [ArcTriple.expand_weight,sum_mul]
  rw [sum_comm]
  refine Eq.trans (b:=∑ _i ∈ range H, ∑ _j ∈ range H, mainTerm q S a)
    (sum_congr rfl fun i hi' => ?_) (by simp [sq,mul_assoc])
  rw [sum_comm]
  refine sum_congr rfl fun j hj' => ?_
  rw [sum_comm]
  exact hi i hi' j hj'

end
end WaveGram
