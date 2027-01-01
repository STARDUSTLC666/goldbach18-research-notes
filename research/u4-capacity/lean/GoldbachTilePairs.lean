import GoldbachTileBlock

/-!
# The integer product equation has at most sixteen solutions in a block
-/

namespace TilePairs
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock

def light (N : ℕ) (X : Finset ℕ) :=
  ∀ a ∈ X, 0 < a ∧ a < N ∧ a.divisors.card ≤ 4

theorem prime {p : ℕ} (hp : p.Prime) : p.divisors.card ≤ 2 := by
  rw [hp.divisors]
  exact (card_insert_le _ _).trans (by simp)

theorem divisors {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x*y).divisors.card ≤ x.divisors.card * y.divisors.card := by
  have h : (x*y).divisors ⊆ (x.divisors ×ˢ y.divisors).image mul := by
    intro d hd
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hx.ne'⟩,
      Nat.mem_divisors.mpr ⟨hv,hy.ne'⟩⟩,he⟩
  exact ((card_le_card h).trans card_image_le).trans_eq (card_product _ _)

variable {N : ℕ} {X D A : Finset ℕ}

theorem removed (hs : Shape N D A) (h : X ⊆ D) : light N X := by
  intro a ha
  obtain ⟨hp,hp'⟩ := hs.1 _ (h ha)
  exact ⟨hp.pos,hp',(prime hp).trans (by decide)⟩

theorem added {b : Table} {r : ℕ} {s : ℝ} (hs : Shape N D A) (h : Grid r s A b) :
    light N (cells b) := by
  intro a ha
  obtain ⟨hu,hv,_⟩ := hs.2.1 _ (h.2.2.2 ha)
  refine ⟨by omega,hv,?_⟩
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,hy,_⟩ := h.2.2.1 _ hxy
  exact (divisors hx.pos hy.pos).trans (Nat.mul_le_mul (prime hx) (prime hy))

theorem range_bound (h : light N X) {e : ℕ × ℕ} (he : e ∈ X ×ˢ X) :
    0 < mul e ∧ mul e < N^2 ∧ (mul e).divisors.card ≤ 16 := by
  obtain ⟨hx,hy⟩ := mem_product.mp he
  obtain ⟨hp,ht,hd⟩ := h _ hx
  obtain ⟨hq,hu,hf⟩ := h _ hy
  rw [sq]
  exact ⟨Nat.mul_pos hp hq,Nat.mul_lt_mul_of_lt_of_lt ht hu,
    (divisors hp hq).trans (Nat.mul_le_mul hd hf)⟩

theorem exact_count (h : light N X) {e : ℕ × ℕ} (he : e ∈ X ×ˢ X) :
    ((X ×ˢ X).filter fun z => mul e = mul z).card ≤ 16 := by
  have hi := range_bound h he
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) hi.2.2
  · intro z hz
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hz).2.symm ▸ dvd_mul_right _ _,hi.1.ne'⟩
  · intro z hz w hw hwz
    have hg : z.1*z.2 = w.1*w.2 := (mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2
    rw [← hwz] at hg
    exact Prod.ext hwz
      (Nat.eq_of_mul_eq_mul_left (h _ (mem_product.mp (mem_filter.mp hz).1).1).1 hg)

end
end TilePairs
