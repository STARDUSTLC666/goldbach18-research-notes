import GoldbachRareKernel

/-!
# Local matrices for the product of two sieve sums
-/

namespace RareCoeff
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareKernel PrimeFamilies ProductWeights

def r (p : ℕ) := (p:ℝ)⁻¹
def atom (p : ℕ) (i : Bool) (x y : ℕ) : ℝ :=
  if i then -r p * wave p x y else 1-r p
def low (p : ℕ) (i j : Bool) : ℝ :=
  if i then (if j then r p * (1-r p) else 0) else (if j then 0 else (1-r p)^2)
def high (p : ℕ) (i j : Bool) : ℝ :=
  if i then (if j then r p * (1-2*r p) else -r p * (1-r p)) else
    (if j then -r p * (1-r p) else 0)

theorem local_expansion {p : ℕ} (hp : p.Prime) (i j : Bool) (x y : ℕ) :
    atom p i x y * atom p j x y = high p i j * wave p x y + low p i j := by
  have ht : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  cases i <;> cases j <;> by_cases h : x % p = y % p <;>
    simp [atom,wave,h,high,low,r] <;> field_simp <;> ring

def localCost (B : Finset ℕ) (p : ℕ) (i j : Bool) : ℝ :=
  if p ∈ B then high p i j else low p i j
def budget (B : Finset ℕ) (p : ℕ) := if p ∈ B then 3*r p else 1-r p

theorem row {p : ℕ} (hp : p.Prime) (B : Finset ℕ) :
    (|localCost B p true true| + |localCost B p true false|) +
    (|localCost B p false true| + |localCost B p false false|) ≤ budget B p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₀ : 0 ≤ r p := by unfold r; positivity
  have h₁ : r p ≤ 1/2 := by
    rw [r,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp'
  have h₂ : 0 ≤ 1-r p := by linarith
  have h₃ : 0 ≤ 1-2*r p := by linarith
  by_cases h : p ∈ B
  · simp [budget,localCost,h,high,abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₂,
      abs_of_nonneg h₃]
    nlinarith only [sq_nonneg (r p)]
  simp [budget,localCost,h,low,abs_mul,abs_of_nonneg h₀,abs_of_nonneg h₂]
  exact le_of_eq (by ring)

theorem binary (P : Finset ℕ) (w : ℕ → Bool → ℝ) :
    ∑ I ∈ P.powerset, ∏ p ∈ P, w p (decide (p ∈ I)) =
      ∏ p ∈ P, (w p true + w p false) := by
  rw [← ProductWeights.expand P (fun p => w p true) (fun p => w p false)]
  refine sum_congr rfl fun I _ => prod_congr rfl fun p _ => ?_
  by_cases h : p ∈ I <;> simp [h]

def coefficient (P B I J : Finset ℕ) :=
  ∏ p ∈ P, localCost B p (decide (p ∈ I)) (decide (p ∈ J))

theorem full {P : Finset ℕ} (hg : good P) (B : Finset ℕ) :
    ∑ I ∈ P.powerset, ∑ J ∈ P.powerset, |coefficient P B I J| ≤ ∏ p ∈ P, budget B p := by
  have hi (I : Finset ℕ) (_ : I ∈ P.powerset) :
      ∑ J ∈ P.powerset, |coefficient P B I J| =
        ∏ p ∈ P, (|localCost B p (decide (p ∈ I)) true| +
          |localCost B p (decide (p ∈ I)) false|) := by
    simp only [coefficient,Finset.abs_prod]
    exact binary P (fun p j => |localCost B p (decide (p ∈ I)) j|)
  rw [sum_congr rfl hi,binary P (fun p i => |localCost B p i true| + |localCost B p i false|)]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun p hp => row (hg p hp) B

end
end RareCoeff
