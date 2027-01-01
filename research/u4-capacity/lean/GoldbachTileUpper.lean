import GoldbachTileColumns

/-!
# The two tails together with an arbitrary exceptional family cost at most the U4 budget
-/

namespace TileUpper
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSize TileParts TilePrimes TileAverage TileCut TileCompare TileColumns OrbitOdd OrbitSquare MaskCapacity

def rate (C : ℝ) := 612 * coefficient C
def cost (C : ℝ) := loss C + rate C

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < cost C := by
  have := TileCompare.positive hc
  have := TileColumns.pos hc
  unfold cost rate
  positivity

variable {N p : ℕ} {C : ℝ} {D A : Finset ℕ} {T : Finset Table} {G : Blocks} {S : Lists p}

theorem tails [NeZero p] (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hr : 0 < rows C N) (hm : 0 < volume C N) (hs : Shape N D A) (hk : Capacity C N D)
    (hp : OrbitBand.band N (log (log N)) p) (hf : Part N (volume C N) A T cells)
    (hu : regular (volume C N) p T cells G) (hS : sparse p T (rows C N) S) :
    total p T cells G - rest (volume C N) (rows C N) T cells G S ≤ rate C * N * base N := by
  have h₀ : (0:ℝ) < rows C N := Nat.cast_pos.mpr hr
  apply le_of_mul_le_mul_left _ h₀
  unfold rate
  linarith only [TileTrim.upper hm h₀ hu hS,TileColumns.price hs hk hp hf hc hl]

theorem omitted [NeZero p] (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hr : 0 < rows C N) (hm : 0 < volume C N) (hs : Shape N D A) (hk : Capacity C N D)
    (hp : OrbitBand.band N (log (log N)) p) (hf : Part N (volume C N) A T cells)
    (hu : regular (volume C N) p T cells G) (hS : sparse p T (rows C N) S) :
    2 * (∑ b ∈ T, ∑ χ ∈ (oddSet p \ selected (volume C N) (rows C N) cells G S b),
      val cells G b χ) ≤ rate C * N * base N := by
  have h₀ : (0:ℝ) < rows C N := Nat.cast_pos.mpr hr
  apply le_of_mul_le_mul_left _ h₀
  unfold rate
  linarith only [TileTrim.gone hm h₀ hu hS,TileColumns.price hs hk hp hf hc hl]

theorem middle [NeZero p] (hc : 0 ≤ C) (hl : 1 ≤ log N)
    (hr : 0 < rows C N) (hm : 0 < volume C N) (hs : Shape N D A) (hk : Capacity C N D)
    (hb : TileBudget.Control C N D A)
    (hp : OrbitBand.band N (log (log N)) p) (hf : Part N (volume C N) A T cells)
    (hg : Part N (volume C N) D T G)
    (hu : regular (volume C N) p T cells G) (hS : sparse p T (rows C N) S) :
    |unweighted p D A - rest (volume C N) (rows C N) T cells G S| ≤ cost C * N * base N := by
  have h := abs_le.mp (bridge hs hb (Nat.cast_le.mp hp.2.2.1) hf hg (p:=p))
  have ht := tails hc hl hr hm hs hk hp hf hu hS
  have he := less (volume C N) (rows C N) T cells G S
  unfold cost
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,ht,he]

end
end TileUpper
