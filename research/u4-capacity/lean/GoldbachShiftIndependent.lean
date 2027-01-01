import GoldbachShiftSupply

/-!
# Few vertices in a set can have few larger square-difference neighbours
-/

namespace ShiftIndependent
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section


def free (U : Finset ℕ) := ∀ x ∈ U, ∀ y ∈ U, ∀ m : ℕ, 1 ≤ m → y ≠ x + m^2
def later (U : Finset ℕ) (x : ℕ) := U.filter fun y => ∃ m : ℕ, 1 ≤ m ∧ y = x + m^2
def scarce (U : Finset ℕ) (k : ℕ) := U.filter fun x => (later U x).card < k

def Power : Prop :=
  ∃ c B : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ range n →
    free S → (S.card:ℝ) ≤ B*(n:ℝ)^(1-c)

theorem independent (U : Finset ℕ) (k : ℕ) (V : Finset ℕ) (hv : V ⊆ scarce U k) :
    ∃ S ⊆ V, free S ∧ V.card ≤ k * S.card := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with h|h
    · subst V
      exact ⟨∅,Subset.rfl,by simp [free],by simp⟩
    let x := V.min' h
    have hx : x ∈ V := V.min'_mem h
    have hmin : ∀ y ∈ V, x ≤ y := fun y hy => V.min'_le _ hy
    let J := insert x (later U x)
    have hj : x ∈ J := mem_insert_self _ _
    have hs : V \ J ⊂ V := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hx)).2 hj⟩
    obtain ⟨S,hS,hf,hk⟩ := ih _ hs (hs.1.trans hv)
    have hm (a : ℕ) (ha : a ∈ S) : a ∈ V ∧ a ∉ J := mem_sdiff.mp (hS ha)
    have hn : x ∉ S := fun hh => (hm x hh).2 hj
    refine ⟨insert x S,insert_subset hx (hS.trans sdiff_subset),?_,?_⟩
    · intro a ha b hb m hp he
      have hm' : 0 < m^2 := by positivity
      have ha' : a ∈ V := insert_subset hx (hS.trans sdiff_subset) ha
      rcases mem_insert.mp hb with hb|hb
      · have := hmin a ha'
        omega
      rcases mem_insert.mp ha with hax|ha
      · have hi := (hm b hb).1
        exact (hm b hb).2 (mem_insert_of_mem
          (mem_filter.mpr ⟨(mem_filter.mp (hv hi)).1,m,hp,by rwa [hax] at he⟩))
      exact hf _ ha _ hb m hp he
    · have hh : J.card ≤ k := (card_insert_le _ _).trans (mem_filter.mp (hv hx)).2
      have hi := card_le_card_sdiff_add_card (s:=V) (t:=J)
      rw [card_insert_of_notMem hn,mul_add,mul_one]
      omega

theorem few {c B : ℝ} {n : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ range n → free S → (S.card:ℝ) ≤ B*(n:ℝ)^(1-c))
    {U : Finset ℕ} (hu : U ⊆ range n) (k : ℕ) :
    ((scarce U k).card:ℝ) ≤ k * (B*(n:ℝ)^(1-c)) := by
  obtain ⟨S,hs,hf,hm⟩ := independent U k (scarce U k) (Subset.refl _)
  have ht : S ⊆ U := hs.trans (filter_subset _ _)
  exact (show ((scarce U k).card:ℝ) ≤ (k:ℝ)*S.card by exact_mod_cast hm).trans
    (mul_le_mul_of_nonneg_left (h S (ht.trans hu) hf) (Nat.cast_nonneg _))

end
end ShiftIndependent
