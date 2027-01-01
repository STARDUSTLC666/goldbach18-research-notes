import GoldbachTileUpper

/-!
# A fixed amplitude window with no growing logarithmic endpoints
-/

namespace TileFixed
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts TileAverage TileCut TileCompare OrbitOdd OrbitSquare MaskCapacity TileBudget

def number {p : ℕ} [NeZero p] (m : ℕ) (T : Finset Table) (F G : Blocks) (S : Lists p) :=
  ∑ b ∈ T, (selected m 1224 F G S b).card

def penalty (C : ℝ) := 2*loss C + 4*WaveDiagonal.charge C

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < penalty C := by
  have := TileCompare.positive hc
  have := WaveDiagonal.pos hc
  unfold penalty
  positivity

variable {N m p : ℕ} {C : ℝ} {D A : Finset ℕ} {T : Finset Table} {F G : Blocks} {S : Lists p}

theorem small [NeZero p] (m : ℕ) (T : Finset Table) (F G : Blocks) (S : Lists p) :
    rest m 1224 T F G S ≤ 2448 * m * (number m T F G S:ℝ) := by
  have h (b : Table) : (∑ χ ∈ selected m 1224 F G S b, val F G b χ) ≤
      ((selected m 1224 F G S b).card:ℝ)*(1224*m) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hχ => (mem_filter.mp hχ).2.2.2.le
  have ht := sum_le_sum (s:=T) fun b _ => h b
  rw [← sum_mul,← Nat.cast_sum] at ht
  unfold rest number
  linarith only [ht]

theorem count_bound [NeZero p] (hf : Part N m A T F) (G : Blocks)
    (S : Lists p) : m * (number m T F G S:ℝ) ≤ (p:ℝ) * A.card := by
  have h (b : Table) : ((selected m 1224 F G S b).card:ℝ) ≤ p :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (odd_bound p)
  have ht := sum_le_sum (s:=T) fun b _ => h b
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at ht
  have hu := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hf.inside)
  rw [hf.count,Nat.cast_mul] at hu
  unfold number
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) p)]

theorem baseline [NeZero p] (hs : Shape N D A) (hb : Control C N D A)
    (hp : p.Prime) (hn : p ≤ N) :
    (p:ℝ)*A.card ≤ unweighted p D A + 4*bound C N := by
  have h := (abs_le.mp (subset_energy hs hb hn (Subset.refl A) (Subset.refl D))).1
  have hl : (p:ℝ) ≤ 2*p.totient := by
    rw [Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
    have hi : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  rw [hs.2.2.1] at h
  linarith only [h,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) A.card)]

theorem recover [NeZero p] (hs : Shape N D A) (hb : Control C N D A)
    (hp : p.Prime) (hn : p ≤ N) (hm : 0 < m)
    (hf : Part N m A T F) (hg : Part N m D T G)
    (hu : regular m p T F G) (hS : sparse p T 1224 S) :
    unweighted p D A ≤ 4896*m*(number m T F G S:ℝ) + penalty C * N * base N := by
  have h := (abs_le.mp (bridge hs hb hn hf hg)).2
  have hi := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hf.inside)
  rw [hf.count,Nat.cast_mul] at hi
  have hl := baseline hs hb hp hn
  unfold bound at hl
  unfold penalty
  linarith only [h,hl,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) p),
    TileTrim.upper hm (by norm_num) hu hS,small m T F G S]

end
end TileFixed
