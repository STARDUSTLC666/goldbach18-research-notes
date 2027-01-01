import GoldbachWavePair

/-!
# Simultaneous cancellation of the two individual squares and control of the error in the swap energy
-/

namespace WaveSquares
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveUnits WavePair MaskCapacity ArcDisk ZMod

variable {q : ℕ} [NeZero q]

def joint (q : ℕ) [NeZero q] (D A : Finset ℕ) (p : ℂ) (δ : ℝ) :=
  ‖excess q A A p δ‖^2 + ‖excess q D D p δ‖^2 +
  ‖excess q A D p δ‖^2 + ‖excess q D A p δ‖^2

def gap (q : ℕ) [NeZero q] (D A : Finset ℕ) (p : ℂ) (δ : ℝ) :=
  localEnergy q D A p δ - 4*((disk q p δ).card:ℝ)*D.card

def imbalance (q : ℕ) [NeZero q] (D A : Finset ℕ) (p : ℂ) (δ : ℝ) :=
  localEnergy q ∅ A p δ - localEnergy q ∅ D p δ

theorem polar {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) (p : ℂ) (δ : ℝ) :
    (gap q D A p δ:ℂ) = excess q A A p δ + excess q D D p δ -
      excess q A D p δ - excess q D A p δ := by
  have he : (localEnergy q D A p δ:ℂ) =
      2*(∑ χ ∈ disk q p δ, conj (test χ A)*test χ A) +
      2*(∑ χ ∈ disk q p δ, conj (test χ D)*test χ D) -
      2*(∑ χ ∈ disk q p δ, conj (test χ D)*test χ A) -
      2*(∑ χ ∈ disk q p δ, conj (test χ A)*test χ D) := by
    rw [localEnergy,Complex.ofReal_sum,mul_sum,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun χ _ => ?_
    rw [mass,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul',map_sub,
      Complex.ofReal_ofNat]
    ring
  rw [gap,Complex.ofReal_sub,he,formula,formula,inter_self,inter_self,
    mixed A D (OrbitSquare.disjoint hs).symm,mixed D A (OrbitSquare.disjoint hs),hs.2.2.1]
  push_cast
  ring

theorem bounds {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) (p : ℂ) (δ : ℝ) :
    gap q D A p δ ^ 2 ≤ 4*joint q D A p δ ∧
      imbalance q D A p δ ^ 2 ≤ 2*joint q D A p δ := by
  have ht (x y : ℂ) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans (by
      linarith only [sq_nonneg (‖x‖-‖y‖)])
  have ha (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by simpa using ht x (-y)
  have hr (x : ℝ) : x^2 = ‖(x:ℂ)‖^2 := by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  constructor
  · rw [hr,polar hs,sub_sub,joint]
    refine (ht _ _).trans ?_
    linarith only [ha (excess q A A p δ) (excess q D D p δ),
      ha (excess q A D p δ) (excess q D A p δ)]
  have he : (imbalance q D A p δ:ℂ) = excess q A A p δ - excess q D D p δ := by
    rw [imbalance,square,square,hs.2.2.1,← Complex.ofReal_sub,sub_sub_sub_cancel_right]
  rw [hr,he,joint]
  refine (ht _ _).trans ?_
  linarith only [sq_nonneg ‖excess q A D p δ‖,sq_nonneg ‖excess q D A p δ‖]

theorem variance {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), sqrt N < q → q ≤ N → Odd q → ∀ z : ℂ, ‖z‖ = 1 → ∀ δ : ℝ,
      ∑ t : ZMod q.totient, joint q D A (z*stdAddChar t) δ ≤
        q.totient * (4*WavePair.error C) * (N * base N)^2 := by
  filter_upwards [WavePair.main hc] with N h
  intro D A hs ht q hz hl hq ho z hZ δ
  have hd : Side D A D := Or.inl (Subset.refl _)
  have ha : Side D A A := Or.inr (Subset.refl _)
  have hw (X Y : Finset ℕ) (hx : Side D A X) (hy : Side D A Y) :=
    h D A hs ht X Y hx hy q hz hl hq ho z hZ δ
  simp only [joint,sum_add_distrib]
  exact (add_le_add (add_le_add (add_le_add (hw A A ha ha) (hw D D hd hd))
    (hw A D ha hd)) (hw D A hd ha)).trans_eq (by ring)

end
end WaveSquares
