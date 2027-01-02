import GoldbachGemSpan

/-!
# A small generating subset at every admissible energy order
-/

namespace GemBasis
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open GemInput GemFree GemSpan

def cover (k : ℕ) (A B : Finset ℤ) : Prop :=
  B ⊆ A ∧ rigid k B ∧ ∀ a ∈ A, a ∈ B ∨ generated k B a

def compressed (t D : ℝ) (X k : ℕ) (A : Finset ℤ) : Prop :=
  ∃ B : Finset ℤ, cover k A B ∧
    (B.card:ℝ)^k ≤ (k:ℝ)^k * (X:ℝ)^t * (logScale X)^D

variable {A : Finset ℤ} {X k : ℕ} {t D : ℝ}

theorem seed (a : ℤ) (k : ℕ) : rigid k {a} := by
  intro x y hx hy _ f
  exact sum_congr rfl fun i _ => congrArg f
    ((mem_singleton.mp (hx i)).trans (mem_singleton.mp (hy i)).symm)

theorem maximal (k : ℕ) (ha : A.Nonempty) : ∃ B : Finset ℤ, B.Nonempty ∧ cover k A B := by
  let U := A.powerset.filter (rigid k)
  obtain ⟨a,ha⟩ := ha
  have h₁ : {a} ∈ U := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),seed a k⟩
  obtain ⟨B,hb,hm⟩ := exists_max_image U Finset.card ⟨{a},h₁⟩
  obtain ⟨hs,hr⟩ := mem_filter.mp hb
  have hs' := mem_powerset.mp hs
  have hp : B.Nonempty := card_pos.mp (lt_of_lt_of_le (by simp) (hm _ h₁))
  refine ⟨B,hp,hs',hr,?_⟩
  intro u hu
  by_cases hx : u ∈ B
  · exact Or.inl hx
  right
  by_contra hn
  have ht := hm (insert u B) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hu hs'),GemSpan.extend hr hp hn⟩)
  rw [card_insert_of_notMem hx] at ht
  omega

theorem shrink (hx : 1 ≤ X) (hk : 0 < k)
    (he : ∀ B : Finset ℤ, B.Nonempty → B ⊆ A → energyLower t D X k B) :
    compressed t D X k A := by
  by_cases ha : A.Nonempty
  · obtain ⟨B,hb,hg⟩ := maximal k ha
    exact ⟨B,hg,GemFree.reduce hx hb hg.2.1 (he B hb hg.1)⟩
  rw [not_nonempty_iff_eq_empty.mp ha]
  have hl : 0 < logScale X := by
    have hn : (1:ℝ) ≤ X := by exact_mod_cast hx
    unfold logScale
    linarith only [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * X)]
  refine ⟨∅,⟨Subset.refl _,?_,by simp⟩,?_⟩
  · intro x _ h
    exact (notMem_empty _ (h ⟨0,hk⟩)).elim
  rw [card_empty,Nat.cast_zero,zero_pow hk.ne']
  positivity

end
end GemBasis
