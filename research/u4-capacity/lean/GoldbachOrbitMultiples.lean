import GoldbachOrbitPhase

/-!
# Control the nonunit terms for prime moduli by the number of multiples
-/

namespace OrbitMultiples
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitPhase

theorem exclude {q N : ℕ} (hp : q.Prime) {U : Finset ℕ} (hu : ∀ x ∈ U, 0 < x ∧ x < N) :
    U ⊆ eligible U q ∪ (Icc 1 (N/q)).image (fun j => q*j) := by
  intro x hx
  by_cases hh : x.Coprime q
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,hh⟩)
  have hd := of_not_not (mt hp.coprime_iff_not_dvd.mpr (fun h => hh h.symm))
  obtain ⟨j,rfl⟩ := hd
  obtain ⟨hl,hg⟩ := hu _ hx
  refine mem_union_right _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,?_⟩,rfl⟩)
  rw [Nat.le_div_iff_mul_le hp.pos,mul_comm]
  exact hg.le

theorem loss {q N : ℕ} (hp : q.Prime) {U : Finset ℕ} (hu : ∀ x ∈ U, 0 < x ∧ x < N) :
    (q.totient:ℝ) * U.card ≤ q.totient * ((eligible U q).card:ℝ) + N := by
  have hh := (card_le_card (exclude hp hu)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have hi := (Nat.mul_le_mul_left q.totient hh)
  rw [Nat.mul_add] at hi
  have hk := (Nat.mul_le_mul_right (N/q) (Nat.totient_le q)).trans (Nat.mul_div_le N q)
  exact_mod_cast hi.trans (Nat.add_le_add_left hk _)

end
end OrbitMultiples
