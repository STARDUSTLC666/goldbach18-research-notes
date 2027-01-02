import GoldbachGemInput

/-!
# Equal sums with only trivial rearrangements have small energy
-/

namespace GemFree
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open GemInput

def rigid (k : ℕ) (A : Finset ℤ) : Prop :=
  ∀ x y : Fin k → ℤ, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) →
    (∑ i, x i) = ∑ i, y i → ∀ f : ℤ → ℤ, (∑ i, f (x i)) = ∑ i, f (y i)

variable {k : ℕ} {A : Finset ℤ}

def hits (x : Fin k → ℤ) (a : ℤ) : ℤ := ∑ i, if x i = a then (1 : ℤ) else 0

theorem support (h : rigid k A) (x y : Fin k → A)
    (he : (∑ i, (x i : ℤ)) = ∑ i, (y i : ℤ)) (j : Fin k) :
    ∃ i, x i = y j := by
  by_contra! hn
  have h₁ := h (fun i => x i) (fun i => y i) (fun i => (x i).prop)
    (fun i => (y i).prop) he (fun u => if u = (y j : ℤ) then 1 else 0)
  have hz : (∑ i, if (x i : ℤ) = (y j : ℤ) then (1 : ℤ) else 0) = 0 :=
    sum_eq_zero fun i _ => ite_eq_right (fun hi => hn i (Subtype.ext hi))
  have hh : (1:ℤ) ≤ ∑ i, if (y i : ℤ) = (y j : ℤ) then (1 : ℤ) else 0 := by
    have h' := single_le_sum (f:=fun i => if (y i : ℤ) = (y j : ℤ) then (1:ℤ) else 0)
      (fun _ _ => by split <;> norm_num) (mem_univ j)
    simpa only [ite_eq_left] using h'
  exact one_ne_zero (le_antisymm (hh.trans_eq (h₁.symm.trans hz)) zero_le_one)

theorem upper (h : rigid k A) : additiveEnergy k A ≤ A.card^k * k^k := by
  let f : ((Fin k → A) × (Fin k → Fin k)) → ((Fin k → A) × (Fin k → A)) :=
    fun z => (z.1, z.1 ∘ z.2)
  unfold additiveEnergy
  have hu : (univ.image f).card ≤ A.card^k * k^k := by
    refine card_image_le.trans_eq ?_
    simp
  refine (card_le_card ?_).trans hu
  rintro ⟨x,y⟩ hxy
  choose g hg using support h x y (mem_filter.mp hxy).2
  exact mem_image.mpr ⟨(x,g),mem_univ _,Prod.ext rfl (funext hg)⟩

theorem reduce {X : ℕ} {t D : ℝ} (hx : 1 ≤ X) (ha : A.Nonempty)
    (hr : rigid k A) (he : energyLower t D X k A) :
    (A.card:ℝ)^k ≤ (k:ℝ)^k * (X:ℝ)^t * (logScale X)^D := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  have hl : 0 < logScale X := by
    have hn : (1:ℝ) ≤ X := by exact_mod_cast hx
    unfold logScale
    linarith only [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * X)]
  have hc : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hu := (show (A.card:ℝ)^(2*k)*(X:ℝ)^(-t)*logScale X^(-D) ≤
      (additiveEnergy k A:ℝ) from he).trans (Nat.cast_le.mpr (upper hr))
  rw [Real.rpow_neg hp.le,Real.rpow_neg hl.le,two_mul,pow_add] at hu
  push_cast at hu
  field_simp at hu
  linarith only [hu]

end
end GemFree
