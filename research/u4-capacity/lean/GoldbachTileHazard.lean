import GoldbachTileRemaining

/-!
# For each block only a few primes can identify two inputs up to sign
-/

namespace TileHazard
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSpread OrbitSplit

def factors (Q : Finset ℕ) (d : ℕ) := Q.filter fun p => 0 < d ∧ p ∣ d
def hits (Q X : Finset ℕ) := (X ×ˢ X).biUnion fun e =>
  factors Q (e.1+e.2) ∪ factors Q (e.1-e.2)

variable {N p x y : ℕ} {Q X : Finset ℕ}

theorem few (hn : 2 ≤ N) (hq : pool N Q) {d : ℕ} (hd : d < N^2) :
    (factors Q d).card ≤ 3 := by
  by_cases hc : 0 < d
  · exact Nat.le_of_lt_succ (TileSpread.sparse (by omega : 1 ≤ N)
      (Q:=factors Q d) (fun p hp => hq p (mem_filter.mp hp).1)
      hc hd (fun _ hp => (mem_filter.mp hp).2.2))
  simp [factors,hc]

theorem count (hn : 2 ≤ N) (hq : pool N Q) (hx : ∀ x ∈ X, x < N) :
    (hits Q X).card ≤ 6 * X.card^2 := by
  refine card_biUnion_le.trans ?_
  have h (e : ℕ × ℕ) (he : e ∈ X ×ˢ X) :
      (factors Q (e.1+e.2) ∪ factors Q (e.1-e.2)).card ≤ 6 := by
    obtain ⟨ha,hb⟩ := mem_product.mp he
    have ht : e.1 + e.2 < N^2 := by nlinarith [hx _ ha,hx _ hb]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (few hn hq ht) (few hn hq (by omega : e.1-e.2 < N^2)))
  exact (sum_le_sum h).trans_eq (by rw [sum_const,smul_eq_mul,card_product];ring)

theorem equal (hp : p ∈ Q) (hx : x ∈ X) (hy : y ∈ X)
    (he : x ≠ y) (h : x ≡ y [MOD p]) : p ∈ hits Q X := by
  rcases lt_or_gt_of_ne he with h₁|h₁
  · exact mem_biUnion.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,mem_union_right _
      (mem_filter.mpr ⟨hp,Nat.sub_pos_of_lt h₁,(Nat.modEq_iff_dvd' h₁.le).mp h⟩)⟩
  exact mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,mem_union_right _
    (mem_filter.mpr ⟨hp,Nat.sub_pos_of_lt h₁,(Nat.modEq_iff_dvd' h₁.le).mp h.symm⟩)⟩

theorem opposite (hp : p ∈ Q) (hx : x ∈ X) (hy : y ∈ X) (ht : 0 < x) (h : p ∣ x+y) :
    p ∈ hits Q X :=
  mem_biUnion.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,mem_union_left _
    (mem_filter.mpr ⟨hp,Nat.add_pos_left ht _,h⟩)⟩

theorem clear (hp : p ∈ Q) (hu : ∀ x ∈ X, 0 < x)
    (hn : p ∉ hits Q X) (hx : x ∈ X) (hy : y ∈ X) : ¬clash p x y := by
  rintro (⟨he,h⟩|h)
  · exact hn (equal hp hx hy he h)
  exact hn (opposite hp hx hy (hu x hx) h)

end
end TileHazard
