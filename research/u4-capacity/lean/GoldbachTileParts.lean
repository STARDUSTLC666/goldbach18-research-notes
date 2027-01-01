import GoldbachTileVolume
import GoldbachTileFourth

/-!
# Families of disjoint equally sized blocks on both sides
-/

namespace TileParts
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileSize TileBlock TilePartition TilePairs TileSupply TilePrimes TileLift MaskCapacity

abbrev Blocks := Table → Finset ℕ

structure Part (N m : ℕ) (X : Finset ℕ) (T : Finset Table) (F : Blocks) : Prop where
  separate : (T:Set Table).PairwiseDisjoint F
  inside : T.biUnion F ⊆ X
  shortfall : ((X \ T.biUnion F).card:ℝ) ≤ 674 * base N
  simple : ∀ b ∈ T, light N (F b)
  size : ∀ b ∈ T, (F b).card = m

def paired (f : ℕ → ℕ → ℕ) (q : ℕ) (b : Table) := (cells b).image (f q)

variable {N m q : ℕ} {X D A I : Finset ℕ} {T : Finset Table} {F : Blocks}
  {C : ℝ} {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ}

theorem Part.sub (h : Part N m X T F) {b : Table} (hb : b ∈ T) : F b ⊆ X :=
  (subset_biUnion_of_mem F hb).trans h.inside

theorem Part.count (h : Part N m X T F) : (T.biUnion F).card = T.card*m := by
  rw [card_biUnion h.separate,sum_congr rfl h.size,sum_const,smul_eq_mul]

theorem Part.loss (h : Part N m X T F) :
    |(X.card:ℝ) - T.card*m| ≤ 674*base N := by
  have he : ((X \ T.biUnion F).card:ℝ) + (T.biUnion F).card = X.card := by
    exact_mod_cast card_sdiff_add_card_eq_card h.inside
  rw [h.count,Nat.cast_mul] at he
  rw [← he,add_sub_cancel_right,abs_of_nonneg (Nat.cast_nonneg _)]
  exact h.shortfall

theorem split (hs : Shape N D A) (ht : matched C N D A I f g T) (hq : q ∈ I) :
    Part N (volume C N) A T cells ∧ Part N (volume C N) D T (paired f q) := by
  obtain ⟨ht,hf,hu⟩ := ht
  have hcard : ∀ b ∈ T, (cells b).card = volume C N := fun b hb =>
    (ht.2 b hb).1.size.trans (by rw [(ht.2 b hb).1.2.1];rfl)
  have he : T.biUnion (paired f q) = (cover T).image (f q) := by
    rw [cover,biUnion_image];rfl
  have hs' : ∀ b ∈ T, cells b ⊆ cover T := fun _ hb => subset_biUnion_of_mem cells hb
  refine ⟨⟨ht.1,ht.sub,hu,fun b hb => added hs (ht.2 b hb).1,hcard⟩,
    ⟨?_,he.symm ▸ hf.sub hq,?_,?_,?_⟩⟩
  · intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨a',ha',hee⟩ := mem_image.mp hd'
    have h := (hf.1 q hq).1 (hs' _ hc ha') (hs' _ hb ha) hee
    exact Finset.disjoint_left.mp (ht.1 hb hc hbc) ha (h ▸ ha')
  · rwa [he,hf.loss hs ht.sub hq]
  · exact fun b hb => removed hs ((hf.restrict (hs' b hb)).sub hq)
  · exact fun b hb => ((hf.restrict (hs' b hb)).size hq).trans (hcard b hb)

end
end TileParts
