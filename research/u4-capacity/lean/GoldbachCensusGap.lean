import GoldbachCensusWeighted

/-!
# Two certificates of unavoidable slack in an unweighted screen list
-/

namespace CensusGap
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusWeighted EchoCap FanFactor WholeEnergy

def spare (N : ℕ) (A Q : Finset ℕ) := slots N Q \ A.image (key N)
def covered (A Q : Finset ℕ) := Q.biUnion (fun q => badSet q A)

variable {N m q r : ℕ} {C : ℝ} {A D Q : Finset ℕ}

theorem unused (hs : Shape N D A) (Q : Finset ℕ) :
    A.card + (spare N A Q).card ≤ (slots N Q).card + (covered A Q).card := by
  let S := A ∩ candidates N Q
  have hu : A ⊆ S ∪ covered A Q := by
    intro x hx
    by_cases hh : ∀ q ∈ Q, x.Coprime q
    · obtain ⟨hv,hp⟩ := mem_filter.mp (CensusRows.subset hs hx)
      exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨hv,hp,
        hs.2.2.2 x (mem_union_right _ hx) x (mem_union_right _ hx),hh⟩⟩)
    push Not at hh
    obtain ⟨q,hq,h⟩ := hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hx,h⟩⟩)
  have he : S.card ≤ (slots N Q ∩ A.image (key N)).card := by
    apply card_le_card_of_injOn (key N)
    · intro x hx
      exact mem_inter.mpr ⟨mem_image.mpr ⟨x,(mem_inter.mp hx).2,rfl⟩,
        mem_image.mpr ⟨x,(mem_inter.mp hx).1,rfl⟩⟩
    exact (injection hs).mono (show (S : Set ℕ) ⊆ A from fun _ h => (mem_inter.mp h).1)
  have ht := (card_le_card hu).trans (card_union_le _ _)
  have hh := card_sdiff_add_card_inter (slots N Q) (A.image (key N))
  unfold spare
  omega

theorem union_le (hs : Shape N D A) (ht : Principal C N D A) (hq : allowed N Q) :
    (covered A Q).card ≤ ∑ d ∈ Q, charge C N d :=
  card_biUnion_le.trans (sum_le_sum fun _ h =>
    CensusWeighted.one hs ht (hq _ h).1 (hq _ h).2)

theorem untested (hs : Shape N D A) (ht : Principal C N D A) (hq : allowed N Q)
    (he : m ≤ (spare N A Q).card) :
    A.card + m ≤ price C N Q := by
  refine (Nat.add_le_add le_rfl he).trans ((unused hs Q).trans ?_)
  exact Nat.add_le_add le_rfl (union_le hs ht hq)

theorem pair (hs : Shape N D A) (ht : Principal C N D A) (hq : allowed N Q)
    (hx : q ∈ Q) (hy : r ∈ Q) (hne : q ≠ r)
    (he : (badSet q A ∪ badSet r A).card + m ≤ charge C N q + charge C N r) :
    A.card + m ≤ price C N Q := by
  let R := (Q.erase q).erase r
  have hr : r ∈ Q.erase q := mem_erase.mpr ⟨hne.symm,hy⟩
  have hR : R ⊆ Q := (erase_subset _ _).trans (erase_subset _ _)
  have hQ : insert q (insert r R) = Q := by
    unfold R
    rw [insert_erase hr,insert_erase hx]
  have h₁ : covered A Q = (badSet q A ∪ badSet r A) ∪ covered A R := by
    conv_lhs => rw [← hQ]
    simp only [covered,biUnion_insert,union_assoc]
  have h₂ : (∑ d ∈ Q, charge C N d) =
      charge C N q + (charge C N r + ∑ d ∈ R, charge C N d) := by
    rw [← add_sum_erase _ _ hx,← add_sum_erase _ _ hr]
  have h₃ := union_le hs ht (show allowed N R from fun d h => hq d (hR h))
  have h₄ := unused hs Q
  rw [h₁] at h₄
  have h₅ := card_union_le (badSet q A ∪ badSet r A) (covered A R)
  change _ ≤ (slots N Q).card + ∑ d ∈ Q, charge C N d
  omega

theorem lower (hs : Shape N D A) (ht : Principal C N D A) (hq : allowed N Q)
    (h : m ≤ (spare N A Q).card ∨ ∃ q ∈ Q, ∃ r ∈ Q, q ≠ r ∧
      (badSet q A ∪ badSet r A).card + m ≤ charge C N q + charge C N r) :
    D.card + m ≤ price C N Q := by
  rw [hs.2.2.1]
  rcases h with h|⟨_,hx,_,hy,hne,he⟩
  · exact untested hs ht hq h
  exact pair hs ht hq hx hy hne he

end
end CensusGap
