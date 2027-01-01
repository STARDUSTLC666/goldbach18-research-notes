import GoldbachTileSpread

/-!
# Many primes in the required interval from the prime number theorem
-/

namespace TilePrimes
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileSize TileSpread

def cap (N : ℕ) := (N:ℝ) / log (log N)
def market (N : ℕ) := PrimeBand.band (cap N / 2) (cap N)
def volume (C : ℝ) (N : ℕ) := rows C N * ⌈depth N⌉₊

theorem band_mass :
    ∀ᶠ x : ℝ in atTop, x / 4 ≤ ∑ p ∈ PrimeBand.band (x/2) x, log p := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have ht : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [eventually_gt_atTop 0,h.eventually
    (lt_mem_nhds (by norm_num : (5:ℝ)/6 < 1)),(h.comp ht).eventually
    (gt_mem_nhds (by norm_num : (1:ℝ) < 7/6))] with x hx ha hb
  have hu : PrimeBand.primes (x/2) ⊆ PrimeBand.primes x := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := (PrimeBand.mem_primes (by positivity)).mp hp
    exact (PrimeBand.mem_primes hx.le).mpr ⟨h₁.trans (by linarith),h₂⟩
  change 5/6 < Chebyshev.theta x / x at ha
  change Chebyshev.theta (x/2) / (x/2) < 7/6 at hb
  rw [lt_div_iff₀ hx,Chebyshev.theta_eq_sum_primesLE] at ha
  rw [div_lt_iff₀ (by positivity),Chebyshev.theta_eq_sum_primesLE] at hb
  have he := sum_sdiff hu (f:=fun p : ℕ => log p)
  unfold PrimeBand.band
  unfold PrimeBand.primes at he ⊢
  linarith

theorem floor_bound :
    ∀ᶠ N : ℕ in atTop, sqrt N ≤ cap N / 2 := by
  filter_upwards [ProfileSquares.asymptotics,RareCut.slow 1 2] with N hn hu
  have he := hn.2.2.1
  have hl := hn.2.2.2.1
  have hp := zero_lt_one.trans_le he
  rw [pow_one] at hu
  rw [cap,le_div_iff₀ (by norm_num),le_div_iff₀ hp]
  have hh : 2*log (log N) ≤ sqrt N := by linarith
  linarith only [mul_le_mul_of_nonneg_left hh (sqrt_nonneg (N:ℝ)),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]

theorem prime_supply :
    ∀ᶠ N : ℕ in atTop, pool N (market N) ∧ cap N / 4 ≤ (market N).card * log N := by
  have ht : Tendsto cap atTop atTop := tendsto_atTop_mono'
    atTop (floor_bound.mono fun N h => (show sqrt N ≤ cap N by
      linarith [Real.sqrt_nonneg (N:ℝ)]))
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [floor_bound,ProfileSquares.asymptotics,ht.eventually band_mass] with N hf hn hm
  have he := hn.2.2.1
  have hp := zero_lt_one.trans_le he
  have hq : pool N (market N) := by
    intro p h
    have hb : 0 ≤ cap N := by unfold cap; positivity
    obtain ⟨hl,hu,ht⟩ := (PrimeBand.mem_band (by positivity) hb).mp h
    have hs := (le_div_iff₀ hp).mp hu
    refine ⟨ht,hf.trans_lt hl,(le_mul_of_one_le_right (Nat.cast_nonneg _) he).trans hs,?_,hs⟩
    rw [cap,div_lt_iff₀ (by norm_num),div_lt_iff₀ hp] at hl
    linarith
  refine ⟨hq,hm.trans ?_⟩
  simpa only [market,sum_const,nsmul_eq_mul] using sum_le_sum (s:=market N)
    (fun p h => Real.log_le_log (Nat.cast_pos.mpr (hq p h).1.pos) (hq p h).2.2.1)

end
end TilePrimes
