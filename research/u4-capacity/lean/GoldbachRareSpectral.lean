import GoldbachRareExpansion

/-!
# The mean and nonconstant parts of the sieve square
-/

namespace RareSpectral
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies RareKernel RareCoeff RareExpansion PeriodBlocks BalanceMask

def form (N : ℕ) (P : Finset ℕ) (z : ℕ) (f : ℕ → ℝ) :=
  ∑ y ∈ range N, ∑ x ∈ range N, f y * f x * (linear P z x y)^2

theorem diagonal {P : Finset ℕ} (hg : good P) (N z : ℕ) (f : ℕ → ℝ) :
    form N P z f = ∑ B ∈ P.powerset, fourier P z B * energy N f (value B) := by
  have hh (y x : ℕ) : f y * f x * (linear P z x y)^2 =
      ∑ B ∈ P.powerset, fourier P z B * (f y * f x * kernel B x y) := by
    rw [square hg,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold form
  simp_rw [hh]
  simp_rw [show ∀ y, ∑ x ∈ range N, ∑ B ∈ P.powerset,
      fourier P z B * (f y * f x * kernel B x y) = ∑ B ∈ P.powerset, ∑ x ∈ range N,
      fourier P z B * (f y * f x * kernel B x y) by intro; exact sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun B hb => ?_
  rw [← quadratic (hg.sub (mem_powerset.mp hb))]
  simp only [mul_sum]

theorem constant_bound {P : Finset ℕ} (hg : good P) (z : ℕ) :
    |fourier P z ∅| ≤ AvoidRows.density P zeros := by
  simpa [budget,r,AvoidRows.density,AvoidRows.freq,zeros,one_div] using bounded hg z ∅

theorem high_bound {P B : Finset ℕ} {Y : ℝ} (hg : good P) (hy : 3 ≤ Y)
    (hp : ∀ p ∈ P, Y ≤ p) (hb : B ⊆ P) (hn : B ≠ ∅) (z : ℕ) :
    |fourier P z B| ≤ 3/Y := by
  have hy' : 0 < Y := by linarith
  have hl (p : ℕ) (h : p ∈ P) : 0 ≤ budget B p ∧ budget B p ≤ 1 := by
    have hx := hy.trans (hp p h)
    have h₁ : r p ≤ 1/3 := by
      rw [r,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hx
    have h₂ : 0 ≤ r p := by unfold r; positivity
    unfold budget
    split <;> constructor <;> linarith
  obtain ⟨p,h⟩ := nonempty_iff_ne_empty.mpr hn
  refine (bounded hg z B).trans ?_
  rw [← mul_prod_erase _ _ (hb h)]
  have h₁ : ∏ q ∈ P.erase p, budget B q ≤ 1 := by
    have ht := prod_le_prod₀ (s:=P.erase p) (f:=budget B) (g:=fun _ => (1:ℝ))
      (fun q hq => (hl q (mem_erase.mp hq).2).1) (fun q hq => (hl q (mem_erase.mp hq).2).2)
    simpa using ht
  refine (mul_le_of_le_one_right (hl p (hb h)).1 h₁).trans ?_
  rw [budget,ite_eq_left h,r,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hy' (hp _ (hb h))

theorem constant_energy (N : ℕ) (f : ℕ → ℝ) :
    energy N f (value ∅) = (∑ n ∈ range N, f n)^2 := by
  rw [← quadratic (show good ∅ by simp [good]),sq,sum_mul]
  simp [kernel,mul_sum]

end
end RareSpectral
