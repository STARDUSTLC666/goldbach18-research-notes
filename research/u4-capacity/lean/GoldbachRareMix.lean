import GoldbachRareQuadratic

/-!
# A uniform bilinear bound from two applications of the quadratic estimate
-/

namespace RareMix
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies PeriodBlocks RareKernel RareCoeff RareExpansion RareSpectral
  RareQuadratic BalanceMask

def cross (N : ℕ) (P : Finset ℕ) (z : ℕ) (f g : ℕ → ℝ) :=
  ∑ y ∈ range N, ∑ x ∈ range N, g y * f x * (linear P z x y)^2

theorem symmetric (P : Finset ℕ) (z x y : ℕ) : linear P z x y = linear P z y x := by
  refine sum_congr rfl fun I _ => prod_congr rfl fun p _ => ?_
  simp only [atom,wave,eq_comm (a:=x % p) (b:=y % p)]

theorem commute (N : ℕ) (P : Finset ℕ) (z : ℕ) (f g : ℕ → ℝ) :
    cross N P z f g = cross N P z g f := by
  unfold cross
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [symmetric P z x y,mul_comm (g y)]

theorem polarization (N : ℕ) (P : Finset ℕ) (z : ℕ) (f g : ℕ → ℝ) :
    form N P z (fun n => f n + g n) - form N P z (fun n => f n - g n) =
      4 * cross N P z f g := by
  rw [show (4:ℝ) * cross N P z f g = 2 * cross N P z f g + 2 * cross N P z g f by
    rw [commute N P z g f]; ring]
  unfold form cross
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem small_error {N z : ℕ} {P : Finset ℕ} {Y : ℝ}
    (hg : good P) (hy : 3 ≤ Y) (hp : ∀ p ∈ P, Y ≤ p)
    (hq : ((z^2:ℕ):ℝ)^4 ≤ N) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 2) :
    |form N P z f - fourier P z ∅ * (∑ n ∈ range N, f n)^2| ≤ 36 * (N:ℝ)^2 / Y := by
  have h₀ : 0 < Y := by linarith
  have hh (n : ℕ) (_ : n ∈ range N) : (f n)^2 ≤ 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf n) 2
    rw [sq_abs] at h
    exact h.trans_eq (by norm_num)
  have hi := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul] at hi
  refine (deviation hg hy hp hq f).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 3*(N:ℝ)))
    (by positivity : 0 ≤ 3/Y)).trans_eq (by ring)

theorem mixing {N z : ℕ} {P : Finset ℕ} {Y : ℝ}
    (hg : good P) (hy : 3 ≤ Y) (hp : ∀ p ∈ P, Y ≤ p)
    (hq : ((z^2:ℕ):ℝ)^4 ≤ N) {f g : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ 1) (hg' : ∀ n, |g n| ≤ 1) :
    cross N P z f g ≤ fourier P z ∅ * (∑ n ∈ range N, f n) * (∑ n ∈ range N, g n) +
      18 * (N:ℝ)^2 / Y := by
  have h₁ := (abs_le.mp (small_error hg hy hp hq (f:=fun n => f n + g n) (fun n =>
    (abs_add_le _ _).trans (by linarith only [hf n,hg' n])))).2
  have h₂ := (abs_le.mp (small_error hg hy hp hq (f:=fun n => f n - g n) (fun n =>
    (abs_sub _ _).trans (by linarith only [hf n,hg' n])))).1
  rw [sum_add_distrib] at h₁
  rw [sum_sub_distrib] at h₂
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,polarization N P z f g]

end
end RareMix
