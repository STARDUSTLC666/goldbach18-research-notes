import GoldbachGemFree

/-!
# Recovering an omitted integer from a short relation on the retained ones
-/

namespace GemSpan
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open GemFree

variable {k : ℕ} {B : Finset ℤ} {a : ℤ}

def substAt (a b : ℤ) (x : Fin k → ℤ) (i : Fin k) := if x i = a then b else x i

def generated (k : ℕ) (B : Finset ℤ) (a : ℤ) : Prop :=
  ∃ q : ℤ, q ≠ 0 ∧ |q| ≤ (k:ℤ) ∧ ∃ x y : Fin k → ℤ,
    (∀ i, x i ∈ insert 0 B) ∧ (∀ i, y i ∈ insert 0 B) ∧
    q * a = (∑ i, x i) - ∑ i, y i

theorem tally (x : Fin k → ℤ) (a : ℤ) : 0 ≤ hits x a ∧ hits x a ≤ k := by
  refine ⟨sum_nonneg fun _ _ => by split <;> norm_num,?_⟩
  calc
    _ ≤ ∑ _i : Fin k, (1:ℤ) := sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

theorem replace_sum (x : Fin k → ℤ) (a b : ℤ) (f : ℤ → ℤ) :
    (∑ i, f (substAt a b x i)) = (∑ i, f (x i)) + hits x a * (f b - f a) := by
  rw [hits,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold substAt
  split <;> simp_all

theorem values (x : Fin k → ℤ) (hx : ∀ i, x i ∈ insert a B) {b : ℤ}
    {D : Finset ℤ} (hb : b ∈ D) (hs : B ⊆ D) (i : Fin k) : substAt a b x i ∈ D := by
  unfold substAt
  split
  · exact hb
  · exact hs ((mem_insert.mp (hx i)).resolve_left (by assumption))

theorem solve (x y : Fin k → ℤ) (hx : ∀ i, x i ∈ insert a B) (hy : ∀ i, y i ∈ insert a B)
    (h : (∑ i, x i) = ∑ i, y i) (hu : hits x a ≠ hits y a) : generated k B a := by
  refine ⟨hits y a - hits x a,sub_ne_zero.mpr hu.symm,abs_le.mpr ?_,
    substAt a 0 x,substAt a 0 y,values x hx (mem_insert_self ..) (subset_insert ..),
    values y hy (mem_insert_self ..) (subset_insert ..),?_⟩
  · constructor <;> linarith only [(tally x a).1,(tally x a).2,(tally y a).1,(tally y a).2]
  · have h₁ := replace_sum x a 0 (fun z => z)
    have h₂ := replace_sum y a 0 (fun z => z)
    linarith only [h,h₁,h₂]

theorem extend (hr : rigid k B) (hb : B.Nonempty) (hn : ¬generated k B a) :
    rigid k (insert a B) := by
  obtain ⟨b,hb⟩ := hb
  intro x y hx hy he f
  have ht : hits x a = hits y a := by
    by_contra hu
    exact hn (solve x y hx hy he hu)
  have hs : (∑ i, substAt a b x i) = ∑ i, substAt a b y i := by
    rw [replace_sum x a b (fun z => z),replace_sum y a b (fun z => z),he,ht]
  have hf := hr _ _ (values x hx hb (Subset.refl _)) (values y hy hb (Subset.refl _)) hs f
  rw [replace_sum,replace_sum,ht] at hf
  exact add_right_cancel hf

end
end GemSpan
