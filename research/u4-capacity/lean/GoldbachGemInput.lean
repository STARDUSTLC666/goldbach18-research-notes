import GoldbachGemCut

/-!
# Explicit interface for the strong exceptional set

Definitions below from Yafu Wang, goldbach-endpoint-29-225, 007273247fef2a136d81eb41de5fb57f10d94e2c.
Apache-2.0, see gem-Wang-LICENSE.txt. Collected into a local namespace, with no proof imported.
-/

namespace GemInput
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open Filter

noncomputable def logScale (X : ℝ) : ℝ := 1 + Real.log (2 * X)

noncomputable def additiveEnergy (k : ℕ) (A : Finset ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun pair : (Fin k → A) × (Fin k → A) ↦
    (∑ i, (pair.1 i : ℤ)) = ∑ i, (pair.2 i : ℤ))).card

def goldbachRepresentations (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun p ↦ p.Prime ∧ (n-p).Prime)).card

def natEmbedding : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩

def fewSums (X : ℕ) (b : ℝ) : Finset ℤ :=
  ((Finset.Icc X (2*X)).filter (fun n ↦ Even n ∧ (goldbachRepresentations n:ℝ) ≤ b*(n:ℝ)/(Real.log n)^2)).map natEmbedding

def classicalExceptions (X : ℕ) : Finset ℤ :=
  ((Finset.Icc 4 X).filter (fun n ↦ Even n ∧ goldbachRepresentations n = 0)).map natEmbedding

def sumQuarter (X : ℕ) (b : ℝ) (j : Fin 4) : Finset ℤ :=
  (fewSums X b).filter (fun n ↦ (j.val:ℤ)*X ≤ 4*(n-X) ∧ 4*(n-X) ≤ ((j.val:ℤ)+1)*X)

def growthWindow (X : ℕ) (c : ℝ) (k : ℕ) : Prop :=
  (k:ℝ) ≤ c * Real.log X * Real.log (Real.log (logScale X)) / (Real.log (logScale X))^2

def energyLower (t C : ℝ) (X k : ℕ) (A : Finset ℤ) : Prop :=
  (A.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-C) ≤ (additiveEnergy k A:ℝ)

def SumEndpoint (t : ℝ) : Prop :=
  ∃ bsum c C D : ℝ, 0 < bsum ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
    (∀ᶠ X : ℕ in atTop,
      ((fewSums X bsum).card : ℝ) ≤ (X:ℝ)^t * logScale X^C ∧
      ((classicalExceptions X).card : ℝ) ≤ D * (X:ℝ)^t * logScale X^C) ∧
    (∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ A : Finset ℤ, A.Nonempty →
      (A ⊆ fewSums X bsum → energyLower t (C + 11*(k:ℝ)) X k A) ∧
      (A ⊆ sumQuarter X bsum 0 → energyLower t (C + 10*(k:ℝ)) X k A))

end
end GemInput
