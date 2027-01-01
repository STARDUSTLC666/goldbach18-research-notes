import GoldbachTileSize

/-!
# Admissibility of the row and column counts
-/

namespace TileRange
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileSize ProfileTransfer MaskCapacity

def good (C : ℝ) (N : ℕ) :=
  1 ≤ log N ∧ 1 ≤ log (log N) ∧ 0 < rows C N ∧ 0 < depth N ∧
  log N ≤ (rows C N:ℝ)*(16*width C*log (log N)) ∧
  0 < upper (C+1) N ∧ 0 < price C N ∧ (rows C N:ℝ) ≤ upper (C+1) N / price C N ∧
  depth N * price C N ^ rows C N ≤ upper (C+1) N / price C N

theorem eventual {C : ℝ} (hc : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, good C N := by
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.logpower 1 (8*width C),
    RareCut.slow 2 1] with N hn hw hu
  have hp : 0 < N := hn.1
  have hl := hn.2.1
  have he := hn.2.2.1
  rw [pow_one] at hw
  obtain ⟨hr,hr',hr'',ha⟩ := control hc hl he hw
  have hg := growth hc hn.1 hl ha
  have hq : 1 ≤ price C N := Real.one_le_rpow hl (zero_le_one.trans (wide hc))
  have hs : log N ≤ depth N := by
    rw [one_mul] at hu
    exact Real.le_sqrt_of_sq_le hu
  have hz := zero_lt_one.trans_le hl
  refine ⟨hl,he,hr,hz.trans_le hs,hr'',?_,zero_lt_one.trans_le hq,?_,hg⟩
  · unfold upper smoothScale
    positivity
  exact (hr'.trans hs).trans ((le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ hq)).trans hg)

theorem price_identity {N : ℕ} (hl : 1 ≤ log N) :
    log N ^ 2 * log (log N) * unitError N = base N := by
  have := zero_lt_one.trans_le hl
  unfold unitError base
  field_simp

theorem small {N : ℕ} (hl : 1 ≤ log N) (he : 1 ≤ log (log N)) :
    unitError N ≤ base N := by
  rw [← price_identity hl]
  exact le_mul_of_one_le_left (by unfold unitError; positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) he)

end
end TileRange
