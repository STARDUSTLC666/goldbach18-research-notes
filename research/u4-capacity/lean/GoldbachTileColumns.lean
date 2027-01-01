import GoldbachTileTrim
import GoldbachTileSimultaneous

/-!
# The total number of columns is at the desired scale
-/

namespace TileColumns
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSize TileParts TilePrimes TileRange MaskCapacity OrbitSieve TilePartition

def coefficient (C : ℝ) := 16 * width C * kappa C
theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < coefficient C := by
  have := positive hc
  have := zero_lt_one.trans_le (wide hc)
  unfold coefficient
  positivity

def Capacity (C : ℝ) (N : ℕ) (D : Finset ℕ) :=
  (D.card:ℝ) ≤ rows C N * (coefficient C * scale N)

theorem size {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → Capacity C N D := by
  filter_upwards [TileRange.eventual hc,OrbitSieve.cardinal hc] with N hn hk
  intro D A hs ht
  have hp := mul_nonneg (positive hc).le (base_nonneg hn.1)
  unfold Capacity coefficient
  rw [← base_scale]
  exact (hk D A hs ht).trans
    ((mul_le_mul_of_nonneg_left hn.2.2.2.2.1 hp).trans_eq (by ring))

variable {N p : ℕ} {C : ℝ} {D A U : Finset ℕ} {T : Finset Table} {g : ℕ → ℕ}

theorem count (hr : 0 < rows C N) (hs : Shape N D A) (hc : Capacity C N D)
    (ht : Tiling (rows C N) (depth N) g A T) :
    (columns T:ℝ) ≤ coefficient C * scale N := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr hr)
  have hu := card_le_card ht.sub
  rw [ht.size,← hs.2.2.1] at hu
  rw [← Nat.cast_mul]
  exact (Nat.cast_le.mpr hu).trans hc

theorem price (hs : Shape N D A) (hc : Capacity C N D)
    (hp : OrbitBand.band N (log (log N)) p) (hf : Part N (volume C N) A T cells)
    (hk : 0 ≤ C) (hl : 1 ≤ log N) :
    (p:ℝ)*T.card*volume C N ≤ rows C N * (coefficient C * N * base N) := by
  have ht : T.card * volume C N ≤ D.card := by
    rw [hs.2.2.1,← hf.count]
    exact card_le_card hf.inside
  have hu : (T.card:ℝ) * volume C N ≤ rows C N * (coefficient C * scale N) := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr ht).trans hc
  rw [← base_scale] at hu
  have hg := base_nonneg hl
  have hi := pos hk
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p)).trans ?_
  have he := mul_le_mul_of_nonneg_right hp.2.2.2.2
    (by positivity : 0 ≤ rows C N * coefficient C * base N)
  linarith only [he]

end
end TileColumns
