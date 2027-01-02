import GoldbachPolarWalk

/-!
# Simultaneous integer approximation on the entire interval
-/

namespace PolarApprox
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix PolarWalk

def sumAt (b : ℤ) (s : List (ℕ → ℝ)) (k : ℕ) := (b:ℝ) + s.sum k

variable {N m : ℕ} {l : ℝ} {h : ℕ → ℝ}

theorem deviation (hn : 2 ≤ N) (hl : 0 < l) (ht : 2*l ≤ 1)
    (hm : log N ≤ l^2*m) (hh : mixture N h) :
    ∃ s : List (ℕ → ℝ), s.length = m ∧ (∀ f ∈ s, f ∈ atoms N) ∧
      ∀ k < N, |s.sum k - m*h k| ≤ 6*l*m := by
  obtain ⟨s,hs,ha,hb⟩ := PolarWalk.run hh hl ht m
  refine ⟨s,hs,ha,fun k hk => ?_⟩
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h₀ : 0 < (N:ℝ) := by linarith
  let r := residual l h s
  have hx : exp |r k| ≤ mass (r k) := by
    unfold mass
    rcases le_total 0 (r k) with he|he
    · rw [abs_of_nonneg he];exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos he];exact le_add_of_nonneg_left (exp_pos _).le
  have hy : mass (r k) ≤ PolarWalk.power N r :=
    single_le_sum (f:=fun i => mass (r i)) (fun _ _ => by unfold mass;positivity) (mem_range.mpr hk)
  have hz : |r k| ≤ 6*l^2*m := by
    apply exp_le_exp.mp
    refine hx.trans (hy.trans (hb.trans ?_))
    have hu : 2*N ≤ exp (2*log N) := by
      rw [two_mul (log N),Real.exp_add,exp_log h₀]
      exact mul_le_mul_of_nonneg_right hN h₀.le
    refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans ?_
    rw [← Real.exp_add,exp_le_exp]
    linarith only [hm]
  unfold r PolarWalk.residual at hz
  rw [hs,abs_mul,abs_of_pos hl] at hz
  apply le_of_mul_le_mul_left _ hl
  linarith only [hz]

theorem votes (hn : 2 ≤ N) (hL : 1 ≤ log N) (hl : 0 < l) (ht : 2*l ≤ 1)
    (hm : log N ≤ l^2*m) (hh : mixture N h) (a : ℝ) :
    ∃ b : ℤ, ∃ s : List (ℕ → ℝ), b = ⌊m*a⌋ ∧ s.length = m ∧ (∀ f ∈ s, f ∈ atoms N) ∧
      ∀ k < N, |sumAt b s k - m*(a+h k)| ≤ 7*l*m := by
  obtain ⟨s,hs,ha,hb⟩ := deviation hn hl ht hm hh
  refine ⟨⌊m*a⌋,s,rfl,hs,ha,fun k hk => ?_⟩
  have hi := Int.floor_le (m*a)
  have hj := Int.lt_floor_add_one (m*a)
  have hw : 1 ≤ l*m := (hL.trans hm).trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [ht,hl] : l^2 ≤ l) (Nat.cast_nonneg _))
  unfold sumAt
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (hb k hk)).1,hj,hw],
    by linarith only [(abs_le.mp (hb k hk)).2,hi,hw]⟩

end
end PolarApprox
