import GoldbachTileExtract

/-!
# Disjoint monochromatic tables and the column count
-/

namespace TilePartition
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSize TileRange ProfileTransfer

def cover (T : Finset Table) := T.biUnion cells
def columns (T : Finset Table) := ∑ b ∈ T, b.2.card
def uniform (g : ℕ → ℕ) (b : Table) := ∃ i : ℕ, ∀ a ∈ cells b, g a = i
def Tiling (r : ℕ) (s : ℝ) (g : ℕ → ℕ) (U : Finset ℕ) (T : Finset Table) :=
  (T:Set Table).PairwiseDisjoint cells ∧ ∀ b ∈ T, Grid r s U b ∧ uniform g b

variable {r : ℕ} {s : ℝ} {U V : Finset ℕ} {T : Finset Table} {g : ℕ → ℕ}

theorem Tiling.mono (h : Tiling r s g U T) (hu : U ⊆ V) : Tiling r s g V T :=
  ⟨h.1, fun b hb => ⟨(h.2 b hb).1.mono hu,(h.2 b hb).2⟩⟩

theorem Tiling.sub (h : Tiling r s g U T) : cover T ⊆ U := by
  intro a ha
  obtain ⟨b,hb,he⟩ := mem_biUnion.mp ha
  exact (h.2 b hb).1.2.2.2 he

theorem Tiling.size (h : Tiling r s g U T) : (cover T).card = r * columns T := by
  rw [cover,card_biUnion h.1,columns,mul_sum]
  exact sum_congr rfl fun b hb => (h.2 b hb).1.size

theorem Tiling.add {b : Table} (h : Tiling r s g (U \ cells b) T)
    (hb : Grid r s U b) (hc : uniform g b) : Tiling r s g U (insert b T) := by
  constructor
  · rw [coe_insert]
    refine h.1.insert fun j hj _ => Finset.disjoint_left.mpr fun a ha hj' => ?_
    exact (mem_sdiff.mp ((h.2 j hj).1.2.2.2 hj')).2 ha
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨hb,hc⟩
    exact (h.mono sdiff_subset).2 j hj

theorem Tiling.factor (h : Tiling r s g U T) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    test χ (cover T) = ∑ b ∈ T, test χ b.1 * test χ b.2 := by
  unfold cover test
  rw [sum_biUnion h.1]
  exact sum_congr rfl fun b hb => (h.2 b hb).1.test_product χ

theorem select {C : ℝ} {N : ℕ} {A J : Finset ℕ} (hg : good C N)
    (hu : U ⊆ balanced C N A) (hj : ∀ a ∈ U, g a ∈ J)
    (h : J.card * (3 * unitError N) < (U.card:ℝ)) :
    ∃ b, Grid (rows C N) (depth N) U b ∧ uniform g b := by
  have he : ∑ i ∈ J, ((U.filter fun a => g a = i).card:ℝ) = U.card := by
    simpa using sum_fiberwise_of_maps_to hj (fun _ => (1:ℝ))
  obtain ⟨i,_,hi⟩ : ∃ i ∈ J, 3*unitError N < ((U.filter fun a => g a = i).card:ℝ) := by
    by_contra! ht
    have := sum_le_sum ht
    rw [he,sum_const,nsmul_eq_mul] at this
    exact h.not_ge this
  obtain ⟨b,hb⟩ := TileExtract.find hg ((filter_subset _ _).trans hu) hi
  exact ⟨b,hb.mono (filter_subset _ _),i,fun a ha => (mem_filter.mp (hb.2.2.2 ha)).2⟩

end
end TilePartition
