import GoldbachTileGrow

/-!
# The dimensions of the arithmetic rectangles
-/

namespace TileSize
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ProfileTransfer

def width (C : ℝ) := (C+1+↑(4:ℕ))*↑(2:ℕ) + ↑(5:ℕ)
def price (C : ℝ) (N : ℕ) := log N ^ width C
def rows (C : ℝ) (N : ℕ) := ⌊log N / (8*width C*log (log N))⌋₊
def depth (N : ℕ) := sqrt (sqrt N)

theorem wide {C : ℝ} (hc : 0 ≤ C) : 1 ≤ width C := by
  unfold width
  norm_num
  linarith

theorem threshold (C : ℝ) {N : ℕ} (hl : 1 ≤ log N) :
    3*upper (C+1) N*(upper (C+1) N / price C N) = 3*unitError N := by
  have h : 0 < log N := zero_lt_one.trans_le hl
  have hp : price C N = smoothScale (C+1) N ^ 2 * log N ^ 5 := by
    unfold price width smoothScale
    rw [rpow_add_natCast h.ne', rpow_mul_natCast h.le, rpow_add_natCast h.ne']
  have hs : 0 < smoothScale (C+1) N := by unfold smoothScale; positivity
  rw [hp]
  unfold upper unitError
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]

theorem control {C : ℝ} (hc : 0 ≤ C) {N : ℕ} (hl : 1 ≤ log N)
    (he : 1 ≤ log (log N)) (hw : 8*width C*log (log N) ≤ log N) :
    0 < rows C N ∧ (rows C N:ℝ) ≤ log N ∧
      log N ≤ (rows C N:ℝ) * (16*width C*log (log N)) ∧
      ((rows C N:ℝ)+1)*width C*log (log N) ≤ log N/4 := by
  have hg : 1 ≤ 8*width C*log (log N) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (wide hc)) he
  have ha := zero_lt_one.trans_le hg
  have hb := zero_lt_one.trans_le hl
  have hr : 0 < rows C N := Nat.floor_pos.mpr ((one_le_div ha).mpr hw)
  have hs : (rows C N:ℝ) * (8*width C*log (log N)) ≤ log N :=
    (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have ht : log N < ((rows C N:ℝ)+1) * (8*width C*log (log N)) :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hu : (1:ℝ) ≤ rows C N := by exact_mod_cast hr
  refine ⟨hr,(le_mul_of_one_le_right (Nat.cast_nonneg _) hg).trans hs,?_,?_⟩
  · linarith only [ht,le_mul_of_one_le_left ha.le hu]
  · linarith only [hw,hs]

theorem growth {C : ℝ} (hc : 0 ≤ C) {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hr : ((rows C N:ℝ)+1)*width C*log (log N) ≤ log N/4) :
    depth N * price C N ^ rows C N ≤ upper (C+1) N / price C N := by
  have hh := zero_lt_one.trans_le hl
  have hp : 0 < price C N := by unfold price; positivity
  have h : 0 < N := hn
  have hs : price C N ^ (rows C N+1) ≤ depth N := by
    unfold depth
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,log_sqrt (sqrt_nonneg _),log_sqrt (Nat.cast_nonneg _)]
    unfold price
    rw [log_rpow hh,Nat.cast_add,Nat.cast_one]
    linarith
  have ht : 1 ≤ smoothScale (C+1) N := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hl (by positivity)) (one_le_pow₀ hl)
  rw [le_div_iff₀ hp,mul_assoc,← pow_succ]
  calc
    _ ≤ depth N * depth N := mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)
    _ = sqrt N := Real.mul_self_sqrt (sqrt_nonneg _)
    _ ≤ upper (C+1) N := le_mul_of_one_le_right (sqrt_nonneg _) ht

end
end TileSize
