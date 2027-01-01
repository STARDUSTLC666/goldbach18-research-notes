import GoldbachTileLift

/-!
# All two by two minors vanish modulo q and are nonzero over the integers
-/

namespace TileMinor
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileLift TilePartition

variable {f : ℕ → ℕ → ℕ} {r q N : ℕ} {s : ℝ} {I D U A : Finset ℕ} {b : Table}

theorem equal_tests (h : Transfer f I D U) (hq : q ∈ I) (χ : DirichletCharacter ℂ q) :
    test χ (U.image (f q)) = test χ U := by
  unfold test
  rw [sum_image (h.1 q hq).1]
  refine sum_congr rfl fun a ha => ?_
  rw [(ZMod.natCast_eq_natCast_iff _ _ q).mpr (((h.1 q hq).2 a ha).2)]

theorem matched_table (hb : Grid r s U b) (h : Transfer f I D U) (hq : q ∈ I)
    (χ : DirichletCharacter ℂ q) :
    test χ ((cells b).image (f q)) = test χ b.1 * test χ b.2 :=
  (equal_tests (h.restrict hb.2.2.2) hq χ).trans (hb.test_product χ)

theorem unequal {d e m n : ℕ} (hd : d.Prime) (hm : m.Prime) (hn : n.Prime)
    (hu : d ≠ m) (hv : d ≠ n) : d*e ≠ m*n := by
  intro he
  have h : d ∣ m*n := he ▸ dvd_mul_right _ _
  rcases hd.dvd_mul.mp h with h|h
  · exact hu ((Nat.prime_dvd_prime_iff_eq hd hm).mp h)
  exact hv ((Nat.prime_dvd_prime_iff_eq hd hn).mp h)

theorem minor (hs : Shape N D A) (hb : Grid r s U b) (h : Transfer f I D U) (hq : q ∈ I)
    {x z y w : ℕ} (hx : x ∈ b.1) (hz : z ∈ b.1) (hy : y ∈ b.2) (hw : w ∈ b.2)
    (hxz : x ≠ z) (hyw : y ≠ w) :
    f q (x*y) * f q (z*w) ≡ f q (x*w) * f q (z*y) [MOD q] ∧
      f q (x*y) * f q (z*w) ≠ f q (x*w) * f q (z*y) := by
  obtain ⟨hin,hc⟩ := h.1 q hq
  obtain ⟨hd,h₁⟩ := hc _ (hb.full hx hy)
  obtain ⟨_,h₂⟩ := hc _ (hb.full hz hw)
  obtain ⟨hm,h₃⟩ := hc _ (hb.full hx hw)
  obtain ⟨hn,h₄⟩ := hc _ (hb.full hz hy)
  constructor
  · apply (h₁.mul h₂).trans
    rw [show x*y*(z*w) = x*w*(z*y) by ring]
    exact (h₃.mul h₄).symm
  · refine unequal (hs.1 _ hd).1 (hs.1 _ hm).1 (hs.1 _ hn).1 (fun he => hyw ?_)
      (fun he => hxz ?_)
    · exact congrArg Prod.snd (hb.inj (x₁:=(x,y)) (x₂:=(x,w))
        (mem_product.mpr ⟨hx,hy⟩) (mem_product.mpr ⟨hx,hw⟩)
        (hin (hb.full hx hy) (hb.full hx hw) he))
    · exact congrArg Prod.fst (hb.inj (x₁:=(x,y)) (x₂:=(z,y))
        (mem_product.mpr ⟨hx,hy⟩) (mem_product.mpr ⟨hz,hy⟩)
        (hin (hb.full hx hy) (hb.full hz hy) he))

end
end TileMinor
