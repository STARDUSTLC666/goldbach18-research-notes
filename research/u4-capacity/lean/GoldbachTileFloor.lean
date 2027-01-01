import GoldbachTileMarks

/-!
# A positive fraction of block-character pairs must be in the fixed window
-/

namespace TileFloor
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts TileAverage TileMarks TileSpread TileFixed TileCut TileCompare

def exceptional (Q : Finset ℕ) (m : ℕ) (T : Finset Table) (F G : Blocks) :=
  (Q.filter fun p => ¬regular m p T F G) ∪
    (Q.filter fun p => (T.card:ℝ) < 4*marks Q T F G p)

variable {N p m : ℕ} {Q D A : Finset ℕ} {T : Finset Table} {F G : Blocks}

theorem bound (hn : 2 ≤ N) (hq : pool N Q) (hf : Part N m A T F) (hg : Part N m D T G) :
    ((exceptional Q m T F G).card:ℝ) ≤ 97*(m:ℝ)^2 := by
  unfold exceptional
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  linarith only [TileAverage.tail (by omega) hq hf hg,TileMarks.few hn hq hf hg]

theorem positive [NeZero p] (hm : 0 < m) (hr : regular m p T F G)
    (h : (p:ℝ)*T.card*m ≤ total p T F G)
    {S : Lists p} (hs : TileCut.sparse p T 1224 S) :
    (p:ℝ)*T.card ≤ 4896*(number m T F G S:ℝ) := by
  have ht := TileTrim.upper hm (by norm_num) hr hs
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr hm)
  linarith only [ht,h,TileFixed.small m T F G S]

theorem population [NeZero p] (hn : 4 ≤ N) (hq : pool N Q) (hp : p ∈ Q)
    (hs : Shape N D A) (hf : Part N m A T F) (hg : Part N m D T G) (hm : 0 < m)
    (he : p ∉ exceptional Q m T F G) :
    regular m p T F G ∧ ∀ S : Lists p, TileCut.sparse p T 1224 S →
      (p:ℝ)*T.card ≤ 4896*(number m T F G S:ℝ) := by
  have hr : regular m p T F G := of_not_not fun h =>
    he (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
  have hc : 4 * marks Q T F G p ≤ (T.card:ℝ) := not_lt.mp fun h =>
    he (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
  have hl : 3 ≤ p := by
    have hg : (2:ℝ) ≤ sqrt N := by
      have hi : (4:ℝ) ≤ N := by exact_mod_cast hn
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hh : 2 < p := by exact_mod_cast hg.trans_lt (hq p hp).2.1
    omega
  exact ⟨hr,fun _ hS => positive hm hr (mass hs hf hg hp (hq p hp).1 hl hc) hS⟩

end
end TileFloor
