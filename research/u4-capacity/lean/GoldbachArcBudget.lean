import GoldbachArcFourier

/-!
# All nonzero dyadic Fourier coefficients of the odd energy have target size
-/

namespace ArcBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcFourier ArcCount OrbitOdd OrbitSieve MaskCapacity ProfileDivisors

def factor (C : ℝ) := 8*constant C

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < factor C := by
  have := positive hc
  unfold factor constant
  positivity

def corr (q m : ℕ) [NeZero q] (D A : Finset ℕ) : ℂ :=
  2 * ∑ χ ∈ oddSet q, χ (m:ZMod q) * (‖test χ A-test χ D‖:ℂ)^2

theorem four (q m : ℕ) [NeZero q] (D A : Finset ℕ) :
    corr q m D A = bilinear q m A A - bilinear q m D A -
      bilinear q m A D + bilinear q m D D := by
  have he (x y z : ℂ) : z*(‖x-y‖:ℂ)^2 =
      z*(conj x*x) - z*(conj x*y) - z*(conj y*x) + z*(conj y*y) := by
    rw [← Complex.conj_mul',map_sub]
    ring
  unfold corr bilinear
  simp_rw [he,sum_add_distrib,sum_sub_distrib]
  ring

theorem uniform {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q →
      ∀ j : ℕ, 1 ≤ j → 2^j ≤ level N ^ 3 →
      ‖corr q (2^j) D A‖ ≤ factor C * N * base N := by
  filter_upwards [ArcCount.full hc] with N h
  intro D A hs ht q hz hq ho j hj hm
  have hh (X : Finset ℕ) (hx : X ⊆ D ∨ X ⊆ A)
      (U : Finset ℕ) (hu : U ⊆ D ∨ U ⊆ A) :
      ‖bilinear q (2^j) X U‖ ≤ 2*constant C*N*base N := by
    have he := h D A hs ht X hx U hu q (NeZero.pos q) hq ho j hj hm
    exact (bound q _ _ _).trans ((add_le_add (he false) (he true)).trans_eq (by ring))
  have hd : D ⊆ D ∨ D ⊆ A := Or.inl (Subset.refl _)
  have ha : A ⊆ D ∨ A ⊆ A := Or.inr (Subset.refl _)
  rw [four]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (hh A ha A ha) (hh D hd A ha)))
      (hh A ha D hd))) (hh D hd D hd)).trans_eq ?_
  unfold factor
  ring

end
end ArcBudget
