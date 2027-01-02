import GoldbachEchoCap

/-!
# What an integer certificate must show for the sharp finite example
-/

namespace EchoMaximum
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoCap RelayPower

def screens : Finset ℕ := {258,205,259,341,377,391,19}
def attainable (N : ℕ) (C : ℝ) : Set ℕ :=
  {k | ∃ D A : Finset ℕ, Shape N D A ∧ Tests C N D A ∧ D.card = k}

def powersOK (D A : Finset ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q], q ≤ 420 → ∃ j : ℕ, j ≤ 3 ∧
    mass (iterate (bias (q:=q) D A) j) ≤ (420:ℝ)^(2^j : ℕ)

theorem root : sqrt (176400:ℕ) = 420 := by norm_num

theorem price : tolerance 0 176400 = 420 := by
  rw [tolerance,root,Real.rpow_zero,mul_one]

theorem allowed : ∀ q ∈ screens, 0 < q ∧ (q:ℝ) ≤ sqrt (176400:ℕ) := by
  intro q hq
  rw [root]
  simp only [screens,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem debit : (∑ q ∈ screens, q.primeFactors.card) = 14 := by
  have h0 : (Nat.primeFactors 258).card = 3 := by
    rw [show (258:ℕ) = 2*3*43 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 2 by decide).primeFactors,
      (show Nat.Prime 3 by decide).primeFactors,
      (show Nat.Prime 43 by decide).primeFactors]
    decide
  have h1 : (Nat.primeFactors 205).card = 2 := by
    rw [show (205:ℕ) = 5*41 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 5 by decide).primeFactors,
      (show Nat.Prime 41 by decide).primeFactors]
    decide
  have h2 : (Nat.primeFactors 259).card = 2 := by
    rw [show (259:ℕ) = 7*37 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 7 by decide).primeFactors,
      (show Nat.Prime 37 by decide).primeFactors]
    decide
  have h3 : (Nat.primeFactors 341).card = 2 := by
    rw [show (341:ℕ) = 11*31 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 11 by decide).primeFactors,
      (show Nat.Prime 31 by decide).primeFactors]
    decide
  have h4 : (Nat.primeFactors 377).card = 2 := by
    rw [show (377:ℕ) = 13*29 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 13 by decide).primeFactors,
      (show Nat.Prime 29 by decide).primeFactors]
    decide
  have h5 : (Nat.primeFactors 391).card = 2 := by
    rw [show (391:ℕ) = 17*23 by decide,
      Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 17 by decide).primeFactors,
      (show Nat.Prime 23 by decide).primeFactors]
    decide
  have h6 : (Nat.primeFactors 19).card = 1 := by
    rw [(show Nat.Prime 19 by decide).primeFactors]
    decide
  norm_num [screens,sum_insert,h0,h1,h2,h3,h4,h5,h6]

theorem upper {D A : Finset ℕ} (hs : Shape 176400 D A) (ht : Tests 0 176400 D A)
    (hu : (slots 176400 screens).card ≤ 8055) : D.card ≤ 11009 := by
  have hh := capacity hs ht allowed
  have hv : screens.card = 7 := by decide
  rw [debit,hv,price] at hh
  have h : (D.card:ℝ) ≤ 11009 := by
    have hp : ((slots 176400 screens).card:ℝ) ≤ 8055 := by exact_mod_cast hu
    push_cast at hh
    linarith only [hh,hp]
  exact_mod_cast h

theorem verified {D A : Finset ℕ} (h : powersOK D A) : Tests 0 176400 D A := by
  intro q inst χ hq
  rw [root] at hq
  obtain ⟨j,_,hv⟩ := h q (by exact_mod_cast hq)
  have hu := certify (by norm_num : (0:ℝ) ≤ 420) hv χ
  rw [read_bias,norm_sub_rev] at hu
  rw [price]
  exact hu

theorem maximum {D A : Finset ℕ} (hu : (slots 176400 screens).card ≤ 8055)
    (hs : Shape 176400 D A) (hk : D.card = 11009) (hv : powersOK D A) :
    IsGreatest (attainable 176400 0) 11009 := by
  refine ⟨⟨D,A,hs,verified hv,hk⟩,?_⟩
  rintro k ⟨U,V,hU,hV,rfl⟩
  exact upper hU hV hu

end
end EchoMaximum
