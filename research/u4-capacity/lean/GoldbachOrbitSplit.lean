import GoldbachOrbitGroup

/-!
# Parity decomposition and the exact diagonal in each translated family
-/

namespace OrbitSplit
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TraceReflection SignalProject OrbitGroup
variable {N m : ℕ} [NeZero N] [NeZero m]

def pair (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (p x : ℕ) :=
  2 * ∑ χ ∈ (family hd ξ).filter (mode b), (χ (p:ZMod N)⁻¹ * χ (x:ZMod N)).re

omit [NeZero m] in
theorem split_pair (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p ∈ points N) (x : ℕ) :
    pair b hd ξ p x = kernel hd ξ p x + SignalProject.sign b * kernel hd ξ (N-p) x := by
  have hv (χ : DirichletCharacter ℂ N) (r : ℕ) :
      sample {x} ∅ r χ = (χ (r:ZMod N)⁻¹ * χ (x:ZMod N)).re := by
    simp [sample,wave,test]
  rw [pair,sum_filter]
  simp_rw [← hv,mul_sum,combine b {x} ∅ hp,hv]
  rw [sum_add_distrib,← mul_sum,← Complex.re_sum,← Complex.re_sum,kernel,kernel]

def clash (m p x : ℕ) := (p ≠ x ∧ p ≡ x [MOD m]) ∨ m ∣ p+x

omit [NeZero m] [NeZero N] in
theorem reflected (hd : m ∣ N) {p x : ℕ} (hp : p < N)
    (h : N-p ≡ x [MOD m]) : m ∣ p+x := by
  have he : p+x ≡ N [MOD m] := by
    simpa only [Nat.add_sub_of_le hp.le] using h.symm.add_left p
  exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hd))

theorem single (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N)
    {p : ℕ} (hp : p ∈ points N) (x : ℕ) :
    |pair b hd ξ p x - (if p=x then (m.totient:ℝ) else 0)| ≤
      2 * m.totient * (if clash m p x then (1:ℝ) else 0) := by
  have hr := (inside hp).2.2
  have hu := OrbitGroup.bound hd ξ hr x
  have hv := OrbitGroup.bound hd ξ (inside (TraceReflection.reflect hp)).2.2 x
  have hw : |SignalProject.sign b| = 1 := by cases b <;> simp [SignalProject.sign]
  have hz : |kernel hd ξ p x - (if p=x then (m.totient:ℝ) else 0)| ≤
      (m.totient:ℝ) * (if clash m p x then (1:ℝ) else 0) := by
    by_cases he : p=x
    · subst x
      rw [diagonal hd ξ hr,ite_eq_left rfl,sub_self,abs_zero]
      split <;> positivity
    rw [ite_eq_right he,sub_zero]
    refine hu.trans ?_
    split
    next h => rw [ite_eq_left (show clash m p x from Or.inl ⟨he,h⟩),mul_one]
    split <;> positivity
  have hy : |SignalProject.sign b * kernel hd ξ (N-p) x| ≤
      (m.totient:ℝ) * (if clash m p x then (1:ℝ) else 0) := by
    rw [abs_mul,hw,one_mul]
    refine hv.trans ?_
    split
    next h => rw [ite_eq_left (show clash m p x from Or.inr (reflected hd (inside hp).2.1 h)),mul_one]
    split <;> positivity
  rw [split_pair b hd ξ hp x,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add hz hy).trans_eq (by ring))

end
end OrbitSplit
