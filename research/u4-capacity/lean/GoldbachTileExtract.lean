import GoldbachTileBlock

/-!
# Extract a multiplication table from any dense subset of the central products
-/

namespace TileExtract
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileSize TileRange TileBlock ProfileTransfer

def vertices (C : ℝ) (N : ℕ) := Icc 1 ⌊upper (C+1) N⌋₊

def edges (V U : Finset ℕ) := (V ×ˢ V).filter fun e => proper e ∧ mul e ∈ U

theorem encode {C : ℝ} {N : ℕ} {A U : Finset ℕ} (hu : U ⊆ balanced C N A) :
    U ⊆ (edges (vertices C N) U).image mul := by
  intro a ha
  obtain ⟨_,p,y,hp,hy,hpy,he,_,ht⟩ := mem_core.mp (hu ha)
  have hv : y ≤ ⌊upper (C+1) N⌋₊ := Nat.le_floor ht.le
  refine mem_image.mpr ⟨(p,y),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,⟨hp,hy,hpy⟩,?_⟩,he⟩
  · exact mem_Icc.mpr ⟨hp.pos,hpy.trans hv⟩
  · exact mem_Icc.mpr ⟨hy.pos,hv⟩
  · change p*y ∈ U
    rwa [he]

theorem find {C : ℝ} {N : ℕ} {A U : Finset ℕ} (hg : good C N)
    (hu : U ⊆ balanced C N A) (h : 3 * unitError N < (U.card:ℝ)) :
    ∃ b, Grid (rows C N) (depth N) U b := by
  obtain ⟨hl,_,_,_,_,hz,hb,hr,hs⟩ := hg
  let V := vertices C N
  let E := edges V U
  have hv : (V.card:ℝ) ≤ upper (C+1) N := by
    simp only [V,vertices,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le hz.le
  have he : E ⊆ V ×ˢ V := filter_subset _ _
  have hm : 3*upper (C+1) N*(upper (C+1) N / price C N) < (E.card:ℝ) := by
    rw [threshold C hl]
    exact h.trans_le (Nat.cast_le.mpr ((card_le_card (encode hu)).trans card_image_le))
  obtain ⟨X,Y,hx,hy,hh⟩ := TileGrow.rectangle hz hb hv he hm hr hs
  obtain ⟨Y',hs',hy'⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hy)
  have hh : X ×ˢ Y' ⊆ E := (product_subset_product (Subset.refl X) hs').trans hh
  refine ⟨(X,Y'),hx,hy',fun e he => (mem_filter.mp (hh he)).2.1,?_⟩
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact (mem_filter.mp (hh he)).2.2

end
end TileExtract
