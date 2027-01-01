import GoldbachOrbitRemaining

/-!
# The nonnegative test energy and its exact four-term expansion
-/

namespace OrbitSquare
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitPhase OrbitOdd OrbitCount OrbitSieve MaskCapacity
variable {N q : ℕ} [NeZero q]

def energy (q : ℕ) [NeZero q] (w : ℕ → ℂ) (D A : Finset ℕ) :=
  2 * ∑ χ ∈ oddSet q, ‖coef w χ D - coef w χ A‖^2

def unweighted (q : ℕ) [NeZero q] (D A : Finset ℕ) :=
  2 * ∑ χ ∈ oddSet q, ‖test χ A - test χ D‖^2

theorem standard (q : ℕ) [NeZero q] (D A : Finset ℕ) :
    energy q (fun _ => 1) D A = unweighted q D A := by
  unfold energy unweighted
  refine congrArg (fun r : ℝ => 2*r) (sum_congr rfl ?_)
  intro χ _
  rw [norm_sub_rev]
  simp [coef,test]

theorem expand (q : ℕ) [NeZero q] (w : ℕ → ℂ) (D A : Finset ℕ) :
    energy q w D A = lane D q w D - lane D q w A - lane A q w D + lane A q w A := by
  have he (x y : ℂ) : ‖x-y‖^2 = (conj x*x).re - (conj x*y).re -
      (conj y*x).re + (conj y*y).re := by
    have hh : ‖x-y‖^2 = (conj (x-y) * (x-y)).re := by
      rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
    rw [hh,map_sub,sub_mul,mul_sub,mul_sub]
    simp only [Complex.sub_re]
    ring
  unfold energy lane
  simp_rw [he,sum_add_distrib,sum_sub_distrib]
  ring

theorem diagonal (q : ℕ) (U : Finset ℕ) :
    U ∩ eligible U q = eligible U q :=
  inter_eq_right.mpr (filter_subset _ _)

theorem disjoint {D A : Finset ℕ} (hs : Shape N D A) : Disjoint D A := by
  exact Finset.disjoint_left.mpr fun x hd ha => (hs.2.1 x ha).2.2 (hs.1 x hd).1

theorem approx (q : ℕ) [NeZero q] {w : ℕ → ℂ} (hw : ∀ x, ‖w x‖ = 1)
    {D A : Finset ℕ} (hs : Shape N D A) :
    |energy q w D A - q.totient * (((eligible D q).card:ℝ) + (eligible A q).card)| ≤
      q.totient * (((links q D D).card:ℝ) + (links q A D).card +
        (links q D A).card + (links q A A).card) := by
  have hd := approximate D q hw D
  have ha := approximate A q hw A
  have hh := approximate D q hw A
  have hk := approximate A q hw D
  have he : A ∩ eligible D q = ∅ :=
    disjoint_iff_inter_eq_empty.mp ((disjoint hs).symm.mono_right (filter_subset _ _))
  have hf : D ∩ eligible A q = ∅ :=
    disjoint_iff_inter_eq_empty.mp ((disjoint hs).mono_right (filter_subset _ _))
  rw [diagonal] at hd ha
  rw [he,card_empty,Nat.cast_zero,mul_zero,sub_zero] at hh
  rw [hf,card_empty,Nat.cast_zero,mul_zero,sub_zero] at hk
  rw [expand,abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp ha,abs_le.mp hh,abs_le.mp hk]

end
end OrbitSquare
