import GoldbachTilePrimes
import GoldbachTileSupply

/-!
# The prime interval contains more primes than the square of the table size
-/

namespace TileVolume
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileSize TilePrimes TileBlock TilePartition TileRange TileSupply TileSpread

theorem size {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 0 < volume C N ∧
      (volume C N:ℝ)^2 ≤ 4 * log N ^ 2 * sqrt N := by
  filter_upwards [TileRange.eventual hc,TwistLevels.logpower 1 (8*width C)] with N hg hw
  rw [pow_one] at hw
  have hr := (control hc hg.1 hg.2.1 hw).2.1
  have hl := hg.1
  have hv : 0 < depth N := hg.2.2.2.1
  have h : 1 ≤ depth N := by
    have h : (1:ℝ) ≤ N := le_trans hl (by linarith [Real.log_le_self (Nat.cast_nonneg (α:=ℝ) N)])
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h)
  have ht : (⌈depth N⌉₊:ℝ) ≤ 2 * depth N := by linarith [Nat.ceil_lt_add_one hv.le]
  refine ⟨Nat.mul_pos hg.2.2.1 (Nat.ceil_pos.mpr hv),?_⟩
  rw [volume,Nat.cast_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hr ht (by positivity) (by positivity)) 2).trans_eq ?_
  rw [mul_pow,mul_pow,depth,sq_sqrt (sqrt_nonneg _)]
  ring

theorem plenty {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, pool N (market N) ∧ 0 < volume C N ∧
      (volume C N:ℝ)^2 < ((market N).card:ℝ) := by
  filter_upwards [size hc,prime_supply,ProfileSquares.asymptotics,RareCut.slow 4 32]
    with N hh hp hn hs
  have hl := hn.2.1
  have he := hn.2.2.1
  have h₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hn.1
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le he
  have ht : log (log N) ≤ log N := by linarith [hn.2.2.2.1]
  refine ⟨hp.1,hh.1,hh.2.trans_lt ?_⟩
  apply lt_of_mul_lt_mul_right _ h₁.le
  refine lt_of_lt_of_le ?_ hp.2
  rw [cap,lt_div_iff₀ (by norm_num),lt_div_iff₀ h₂]
  have h := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (N:ℝ))
  have g := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ log N ^ 3 * sqrt N)
  linarith only [h,g,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),h₀]

theorem count {C : ℝ} {N : ℕ} {g : ℕ → ℕ} {T : Finset Table} {A : Finset ℕ}
    (ht : Tiling (rows C N) (depth N) g A T) :
    (cover T).card = T.card * volume C N := by
  rw [cover,card_biUnion ht.1]
  have hh : ∀ b ∈ T, (cells b).card = volume C N := fun b hb =>
    (ht.2 b hb).1.size.trans (by rw [(ht.2 b hb).1.2.1];rfl)
  rw [sum_congr rfl hh,sum_const,smul_eq_mul]

end
end TileVolume
