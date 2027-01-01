import GoldbachOrbitCount
import GoldbachSlices

/-!
# Average singular factors on multiples of an arbitrary modulus without a second logarithmic loss
-/

namespace OrbitEuler
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ClassParameters MaskCapacity PrimeFamilies OrbitCount

theorem phi_mul {m : ℕ} (hm : 1 ≤ m) : (m.totient:ℝ) * P m = m := by
  have ht : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hn : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h := ClassParameters.totient hm
  rw [← one_div,div_eq_div_iff hn.ne' ht.ne',one_mul,mul_comm] at h
  exact h

theorem cost {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    (m.totient:ℝ) * P (j*m) ≤ m * P j := by
  have he : P (j*m) ≤ P j * P m := by
    unfold P
    rw [Nat.primeFactors_mul (Nat.ne_of_gt hj) (Nat.ne_of_gt hm)]
    exact ClassParameters.union (good.factors j) (good.factors m)
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq
    (by rw [← mul_assoc,mul_right_comm,phi_mul hm])

theorem mean (H : ℕ) :
    ∑ j ∈ Icc 1 H, P j ≤ 6 * (H:ℝ) := by
  by_cases hh : 1 ≤ H
  · have h := MeanFactor.sparse (Y:=H) (T:=1) (Subset.refl (Icc 1 H)) hh le_rfl
    simp only [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_one,Real.log_one,add_zero,mul_one,
      div_one] at h
    unfold P
    linarith only [h]
  rw [show H = 0 from by omega]
  simp

theorem budget {N m : ℕ} (hm : 1 ≤ m) :
    (m.totient:ℝ) * (∑ j ∈ steps m N, P (j*m)) ≤ 12 * (N:ℝ) := by
  rw [mul_sum]
  refine (sum_le_sum (s:=steps m N) (fun _ hj => cost hm (mem_Icc.mp hj).1)).trans ?_
  rw [← mul_sum,steps]
  refine (mul_le_mul_of_nonneg_left (mean _) (Nat.cast_nonneg _)).trans ?_
  have h : (m:ℝ) * ((2*N/m:ℕ):ℝ) ≤ 2*N := by exact_mod_cast Nat.mul_div_le (2*N) m
  linarith only [h]

theorem absorb : ∀ᶠ N : ℕ in atTop, (N:ℝ) * base N ≤ 36 * N.totient * scale N := by
  filter_upwards [ProfileSquares.asymptotics,FactorLoss.upper] with N h he
  have hh : (N:ℝ) ≤ N.totient * (36 * log (log N)) := by
    exact (phi_mul h.1).symm.trans_le (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [← base_scale]
  linarith only [mul_le_mul_of_nonneg_right hh (base_nonneg h.2.1)]

theorem spare : ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^4 ≤ base N := by
  filter_upwards [ProfileSquares.asymptotics] with N h
  have hl := zero_lt_one.trans_le h.2.1
  rw [base,pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := one_le_mul_of_one_le_of_one_le h.2.2.1 h.2.1
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (N:ℝ)*(log N)^3)]

end
end OrbitEuler
