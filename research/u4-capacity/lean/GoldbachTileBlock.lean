import GoldbachTileRange

/-!
# Arithmetic rectangles and their exact sizes
-/

namespace TileBlock
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileSize TileRange ProfileTransfer

abbrev Table := Finset ℕ × Finset ℕ
def mul (e : ℕ × ℕ) := e.1*e.2
def cells (b : Table) := (b.1 ×ˢ b.2).image mul
def proper (e : ℕ × ℕ) := e.1.Prime ∧ e.2.Prime ∧ e.1 ≤ e.2

theorem unique {x y : ℕ × ℕ} (hx : proper x) (hy : proper y) (he : mul x = mul y) :
    x = y := by
  obtain ⟨hx₁,hx₂,hl⟩ := hx
  obtain ⟨hy₁,hy₂,hr⟩ := hy
  unfold mul at he
  have hd : x.1 ∣ y.1*y.2 := he ▸ dvd_mul_right _ _
  have hd' : y.1 ∣ x.1*x.2 := he.symm ▸ dvd_mul_right _ _
  have h₁ : x.1 = y.1 := by
    rcases hx₁.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hx₁ hy₁).mp h
    have hv := (Nat.prime_dvd_prime_iff_eq hx₁ hy₂).mp h
    rcases hy₁.dvd_mul.mp hd' with h'|h'
    · exact ((Nat.prime_dvd_prime_iff_eq hy₁ hx₁).mp h').symm
    have hu := (Nat.prime_dvd_prime_iff_eq hy₁ hx₂).mp h'
    omega
  rw [h₁] at he
  exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hy₁.pos he)

def Grid (r : ℕ) (s : ℝ) (U : Finset ℕ) (b : Table) : Prop :=
  b.1.card = r ∧ b.2.card = ⌈s⌉₊ ∧ (∀ e ∈ b.1 ×ˢ b.2, proper e) ∧ cells b ⊆ U

variable {r : ℕ} {s : ℝ} {U V : Finset ℕ} {b : Table}

theorem Grid.inj (h : Grid r s U b) : Set.InjOn mul ↑(b.1 ×ˢ b.2) :=
  fun x hx y hy => unique (h.2.2.1 x hx) (h.2.2.1 y hy)

theorem Grid.size (h : Grid r s U b) : (cells b).card = r*b.2.card := by
  rw [cells, card_image_iff.mpr h.inj,card_product,h.1]

theorem Grid.mono (h : Grid r s U b) (hu : U ⊆ V) : Grid r s V b :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hu⟩

theorem Grid.full (h : Grid r s U b) {x y : ℕ} (hx : x ∈ b.1) (hy : y ∈ b.2) :
    x*y ∈ U := h.2.2.2 (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)

theorem Grid.occupied (h : Grid r s U b) (hr : 0 < r) (hs : 0 < s) :
    (cells b).Nonempty := by
  rw [← card_pos,h.size]
  exact Nat.mul_pos hr (by rw [h.2.1];exact Nat.ceil_pos.mpr hs)

theorem Grid.test_product (h : Grid r s U b) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    test χ (cells b) = test χ b.1 * test χ b.2 := by
  unfold test cells
  rw [sum_image h.inj,sum_product,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  simp only [mul,Nat.cast_mul,map_mul]

end
end TileBlock
