import GoldbachFanRange

/-!
# The common set is smaller than the available set of primes
-/

namespace FanSupply
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool FanGlobal FanRows ProfileTransfer

def candidates (a : ℝ) (N : ℕ) := N.primesLE ∪ pool a N

theorem supply {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ N : ℕ in atTop, (pool a N).card ≤ (original N).card ∧
      ((candidates a N).card:ℝ) ≤ 4*N/log N := by
  filter_upwards [ready a,total ha (b:=2) ⟨by norm_num,le_rfl⟩,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually pi_bounds,
      ProfileSquares.asymptotics,TwistLevels.logpower 1 (4*(32*a+64))] with N h hr hp hn hl
  have hw := hn.2.1
  have he : J N ≤ V N := le_mul_of_one_le_left (positive hn.1 hw).le hn.2.2.1
  have ht : ((pool a N).card:ℝ) ≤ (32*a+64)*V N := by
    linarith only [he,hr.2,FanPool.size h.1]
  rw [pow_one] at hl
  change 4*(32*a+64)*log (log N) ≤ log N at hl
  have hu : 2 * ((pool a N).card:ℝ) ≤ N/(2*log N) := by
    refine (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold V J
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) N)]
  change (N:ℝ)/(2*log N) ≤ (primes N).card ∧
    ((primes N).card:ℝ) ≤ 2*N/log N at hp
  rw [primes,Nat.floor_natCast] at hp
  have hv : 2 * (pool a N).card ≤ N.primesLE.card := by exact_mod_cast hu.trans hp.1
  constructor
  · have hs : N.primesLE ⊆ insert N (original N) := by
      intro n hm
      obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hm
      exact mem_insert.mpr (h₁.eq_or_lt.imp_right fun ht =>
        mem_filter.mpr ⟨mem_Ioo.mpr ⟨h₂.one_lt,ht⟩,h₂⟩)
    have := (card_le_card hs).trans (card_insert_le _ _)
    omega
  · have hf := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le N.primesLE (pool a N))
    rw [Nat.cast_add] at hf
    unfold candidates
    have hl' : ((pool a N).card:ℝ) ≤ N.primesLE.card := by
      exact_mod_cast (show (pool a N).card ≤ N.primesLE.card by omega)
    rw [show 4 * (N:ℝ) / log N = 2 * (2 * N / log N) by ring]
    linarith only [hf,hl',hp.2]

theorem compare {a C : ℝ} (hb : a < C+1) {N : ℕ} (hl : 1 ≤ log N) :
    pool a N ⊆ balanced C N (pool a N) := by
  intro n hn
  obtain ⟨_,_,_,p,q,hp,hq,hu,he,hx,hy⟩ := props hn
  have hm := rpow_le_rpow_of_exponent_le hl (show a ≤ C+5 by linarith)
  have hh := basic (a:=C+5) hl
  rw [low,high,show C+5-4 = C+1 by ring] at hh
  rw [(basic hl).1] at hx
  rw [(basic hl).2] at hy
  exact mem_core.mpr ⟨hn,p,q,hp,hq,hu,he,
    lt_of_le_of_lt (hh.1.le.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hm)) hx,hy.trans_le ((mul_le_mul_of_nonneg_left hm
      (sqrt_nonneg _)).trans_eq hh.2.symm)⟩

theorem errors : ∀ᶠ N : ℕ in atTop, 1 ≤ J N ∧ unitError N ≤ J N ∧ scale N ≤ J N := by
  filter_upwards [ProfileSquares.asymptotics,RareCut.slow 2 1,TwistLevels.logpower 2 1]
    with N hn hs hl
  have hp := hn.2.1
  rw [one_mul] at hs hl
  have hu : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  refine ⟨?_,div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    (pow_le_pow_right₀ hp (by decide : 2 ≤ 5)),?_⟩
  · rw [J,le_div_iff₀ (by positivity),one_mul]
    exact hs.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  · unfold scale J
    field_simp
    exact hl

end
end FanSupply
