import GoldbachTileBudget

/-!
# A uniform additive error for the full energy and the energy of all matched blocks
-/

namespace TileCompare
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts TileBudget TileAverage OrbitSquare MaskCapacity WaveDiagonal

def loss (C : ℝ) := 8*charge C + 1348
def total (p : ℕ) [NeZero p] (T : Finset Table) (F G : Blocks) :=
  ∑ b ∈ T, unweighted p (G b) (F b)

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < loss C := by
  have := WaveDiagonal.pos hc
  unfold loss
  positivity

variable {C : ℝ} {N m p : ℕ} {D A : Finset ℕ} {T : Finset Table} {F G : Blocks}

theorem offset [NeZero p] (hs : Shape N D A) (hc : Control C N D A)
    (hp : p ≤ N) (hf : Part N m A T F) (hg : Part N m D T G) :
    |total p T F G - T.card * (p.totient * ((m:ℝ)+m))| ≤ 4*bound C N := by
  simpa only [total,sum_sub_distrib,sum_const,nsmul_eq_mul] using
    (abs_sum_le_sum_abs (fun b => unweighted p (G b) (F b) - p.totient * ((m:ℝ)+m)) T).trans
      (pieces hs hc hp hf hg)

theorem residual [NeZero p] (hs : Shape N D A) (hc : Control C N D A)
    (hp : p ≤ N) (hf : Part N m A T F) (hg : Part N m D T G) :
    unweighted p (D \ T.biUnion G) (A \ T.biUnion F) ≤
      (4*charge C+1348) * N * base N := by
  have h := (abs_le.mp (subset_energy hs hc hp
    (sdiff_subset (t:=T.biUnion F)) (sdiff_subset (t:=T.biUnion G)))).2
  have hu := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr ((Nat.totient_le p).trans hp))
    (add_le_add hf.shortfall hg.shortfall) (by positivity) (Nat.cast_nonneg _)
  unfold bound at h
  linarith only [h,hu]

theorem bridge [NeZero p] (hs : Shape N D A) (hc : Control C N D A)
    (hp : p ≤ N) (hf : Part N m A T F) (hg : Part N m D T G) :
    |unweighted p D A - total p T F G| ≤ loss C * N * base N := by
  have h := abs_le.mp (subset_energy hs hc hp (Subset.refl A) (Subset.refl D))
  have h' := abs_le.mp (offset hs hc hp hf hg)
  have he : |p.totient*((A.card:ℝ)+D.card) - T.card*(p.totient*((m:ℝ)+m))| ≤
      (N:ℝ)*(674*base N+674*base N) := by
    rw [show p.totient*((A.card:ℝ)+D.card) - T.card*(p.totient*((m:ℝ)+m)) =
      p.totient * (((A.card:ℝ)-T.card*m)+(D.card-T.card*m)) by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (Nat.cast_le.mpr ((Nat.totient_le p).trans hp))
      ((abs_add_le _ _).trans (add_le_add hf.loss hg.loss)) (abs_nonneg _) (Nat.cast_nonneg _)
  unfold bound at h h'
  unfold loss
  rw [abs_le] at he ⊢
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2,he.1,he.2]

end
end TileCompare
