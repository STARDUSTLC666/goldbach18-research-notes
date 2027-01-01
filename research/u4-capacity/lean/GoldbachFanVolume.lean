import GoldbachFanGlobal

/-!
# Controlling both rounding errors at the exact table dimensions
-/

namespace FanVolume
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPrime TileSize TilePrimes

def unit (C : ℝ) (N : ℕ) := log N / (8*width C*log (log N)) * depth N
def W (N : ℕ) := V N * log (log N) / (log N * depth N)
def factor (C : ℝ) := 32*(C+1)*width C

theorem width_pos {C : ℝ} (hc : 0 ≤ C) : 0 < width C := zero_lt_one.trans_le (wide hc)

theorem identity {C : ℝ} (hc : 0 ≤ C) {N : ℕ} (hn : 0 < N) (hl : 1 ≤ log N)
    (he : 1 ≤ log (log N)) :
    0 < unit C N ∧ 0 < W N ∧ 8*width C*W N*unit C N = V N := by
  have hw := width_pos hc
  have hq : 0 < depth N := by unfold depth;positivity
  have hv : 0 < V N := mul_pos (zero_lt_one.trans_le he) (positive hn hl)
  unfold W unit
  exact ⟨by positivity,by positivity,by field_simp⟩

theorem grow (C : ℝ) (hc : 0 ≤ C) :
    Tendsto (fun N : ℕ => log N / (8*width C*log (log N))) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.logpower 1 (k*(8*width C))] with N hn hk
  have hw := width_pos hc
  have he := hn.2.2.1
  rw [pow_one] at hk
  rw [le_div_iff₀ (by positivity)]
  exact (mul_assoc k (8*width C) _).symm.le.trans hk

theorem rounded {C b : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, unit C N ≤ b * (volume C N:ℝ) ∧
      (volume C N:ℝ) ≤ b * unit C N := by
  have ht : Tendsto depth atTop atTop := Real.tendsto_sqrt_atTop.comp root
  have hg := sub_pos.mpr hb.1
  have hp := zero_lt_one.trans hb.1
  filter_upwards [(grow C hc).eventually (eventually_ge_atTop (b/(b-1))),
    ht.eventually (eventually_ge_atTop (1/(b-1)))] with N hr hs
  let x := log N / (8*width C*log (log N))
  have hx : 0 < x := (div_pos hp hg).trans_le hr
  have hd : 0 < depth N := (div_pos zero_lt_one hg).trans_le hs
  have hh : (rows C N:ℝ) ≤ x := Nat.floor_le hx.le
  have hl : x ≤ b * (rows C N:ℝ) := by
    have h : x < (rows C N:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [mul_lt_mul_of_pos_left h hp,(div_le_iff₀ hg).mp hr]
  have hu : (⌈depth N⌉₊:ℝ) ≤ b*depth N := by
    linarith only [(div_le_iff₀ hg).mp hs,Nat.ceil_lt_add_one hd.le]
  rw [volume,Nat.cast_mul,unit]
  constructor
  · exact (mul_le_mul hl (Nat.le_ceil _) hd.le (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul hh hu (by positivity) hx.le).trans_eq (by unfold x;ring)

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < factor C := by
  have := width_pos hc
  unfold factor
  positivity

end
end FanVolume
