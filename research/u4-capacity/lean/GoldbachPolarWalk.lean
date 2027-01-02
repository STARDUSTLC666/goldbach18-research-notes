import GoldbachPolarMix

/-!
# A deterministic selection of equally weighted signed tests
-/

namespace PolarWalk
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix

def mass (x : ℝ) := exp x + exp (-x)
def grad (x : ℝ) := exp x - exp (-x)
def power (N : ℕ) (x : ℕ → ℝ) := ∑ k ∈ range N, mass (x k)
def residual (l : ℝ) (h : ℕ → ℝ) (s : List (ℕ → ℝ)) (k : ℕ) :=
  l*(s.sum k - s.length * h k)

variable {N : ℕ} {l : ℝ} {h : ℕ → ℝ}

theorem scalar (hl : 0 < l) (ht : 2*l ≤ 1) (x y : ℝ) (hy : |y| ≤ 2) :
    mass (x+l*y) ≤ mass x * (1+4*l^2) + l * grad x * y := by
  have hz : |l*y| ≤ 2*l := by
    rw [abs_mul,abs_of_pos hl,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hy hl.le
  have hs := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,mul_pow] at hs
  have a : exp (l*y) ≤ 1+l*y+4*l^2 := by
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hz.trans ht))).2,hs]
  have b : exp (-(l*y)) ≤ 1-l*y+4*l^2 := by
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      ((abs_neg _).le.trans (hz.trans ht)))).2
    rw [neg_sq] at hh
    linarith only [hh,hs]
  unfold mass grad
  rw [neg_add,exp_add,exp_add]
  linarith only [mul_le_mul_of_nonneg_left a (exp_pos x).le,
    mul_le_mul_of_nonneg_left b (exp_pos (-x)).le]

theorem next_test (hh : mixture N h) (hl : 0 < l) (ht : 2*l ≤ 1) (x : ℕ → ℝ) :
    ∃ f ∈ atoms N, power N (fun k => x k + l*(f k - h k)) ≤ power N x * exp (4*l^2) := by
  let y := fun k => l * grad (x k)
  obtain ⟨f,hf,he⟩ := hh.2 y
  refine ⟨f,hf,?_⟩
  have hv : 0 ≤ power N x := sum_nonneg fun i _ => by unfold mass; positivity
  have hu (k : ℕ) (_ : k ∈ range N) :
      mass (x k + l*(f k - h k)) ≤
        mass (x k)*(1+4*l^2) + (y k*f k - y k*h k) := by
    rw [← mul_sub]
    exact scalar hl ht _ _ ((abs_sub _ _).trans (by linarith only [bounded hf k,hh.1 k]))
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul]
  exact (add_le_of_nonpos_right (sub_nonpos.mpr he)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (4*l^2)]) hv)

theorem run (hh : mixture N h) (hl : 0 < l) (ht : 2*l ≤ 1) (m : ℕ) :
    ∃ s : List (ℕ → ℝ), s.length = m ∧ (∀ f ∈ s, f ∈ atoms N) ∧
      power N (residual l h s) ≤ 2*N * exp (4*l^2*m) := by
  induction m with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    simp [power,residual,mass,mul_comm]
    linarith
  | succ m ih =>
    obtain ⟨s,hs,ha,hb⟩ := ih
    obtain ⟨f,hf,hc⟩ := next_test hh hl ht (residual l h s)
    refine ⟨f::s,by simp [hs],by simpa using And.intro hf ha,?_⟩
    have e : residual l h (f::s) = fun k => residual l h s k + l*(f k-h k) := by
      funext k
      simp [residual]
      ring
    rw [e]
    refine hc.trans ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq ?_)
    rw [mul_assoc,← exp_add,Nat.cast_succ,mul_add (4*l^2),mul_one]

end
end PolarWalk
