import GoldbachTileCut

/-!
# A fourth moment upper bound for both tails and arbitrary sparse deletions
-/

namespace TileTrim
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts TileAverage TileCut TileCompare OrbitOdd

variable {m p : ℕ} {T : Finset Table} {F G : Blocks} {d : ℝ} {S : Lists p}

theorem upper [NeZero p] (hm : 0 < m) (hd : 0 < d)
    (hr : regular m p T F G) (hs : sparse p T d S) :
    d*(total p T F G - rest m d T F G S) ≤ 612*p*T.card*m := by
  have h := sum_le_sum (s:=T) fun b _ => TileCut.one hd m F G S b
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,← sum_mul] at h
  have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (m:ℝ))
  have ht : total p T F G = 2 * ∑ b ∈ T, ∑ χ ∈ oddSet p, val F G b χ := by
    unfold total OrbitSquare.unweighted TileAverage.val
    rw [← mul_sum]
  rw [ht,rest]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hm)
  linarith only [fourth hr,h,hh]

theorem gone [NeZero p] (hm : 0 < m) (hd : 0 < d)
    (hr : regular m p T F G) (hs : sparse p T d S) :
    d * (2 * ∑ b ∈ T, ∑ χ ∈ (oddSet p \ selected m d F G S b), val F G b χ) ≤
      612*p*T.card*m := by
  have he (b : Table) :
      (∑ χ ∈ oddSet p \ selected m d F G S b, val F G b χ) =
        (∑ χ ∈ oddSet p, val F G b χ) - ∑ χ ∈ selected m d F G S b, val F G b χ :=
    eq_sub_of_add_eq (sum_sdiff (filter_subset _ _))
  have h := upper hm hd hr hs
  unfold total OrbitSquare.unweighted rest TileAverage.val at h
  rw [← mul_sum,← mul_sub,← sum_sub_distrib] at h
  simp_rw [he]
  exact h

end
end TileTrim
