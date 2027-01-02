import GoldbachCensusSelect

/-!
# Bounds on the small and the potentially saturated prime factors
-/

namespace CensusScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows FanScale

def a (C : ℝ) := C+268
def bottom (C : ℝ) (N : ℕ) := low (a C) N
def tiny (C : ℝ) (N : ℕ) := primes (bottom C N)
def cut (C : ℝ) (N : ℕ) := 4*low (C+1) N
def active (C : ℝ) (N : ℕ) := primes (cut C N)
def countScale (C : ℝ) (N : ℕ) := low (C+1) N / log N

variable {C : ℝ} {N : ℕ}

theorem threshold (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 0 < cut C N ∧ cut C N ≤ sqrt N ∧
      ((active C N).card:ℝ) ≤ 24 * countScale C N ∧
      (primes (N / cut C N)).card ≤ cap C N := by
  have hh : Tendsto (cut C) atTop atTop := ((grows (C+1)).const_mul_atTop'
    (by norm_num : (0:ℝ) < 4))
  obtain ⟨M,hm⟩ := eventually_atTop.1 pi_bounds
  filter_upwards [ProfileSquares.asymptotics,CapacityUpper.lower_wide (C+1-4),
    hh.eventually (eventually_ge_atTop M),root.eventually (eventually_ge_atTop M),
    TwistLevels.grow.eventually (eventually_ge_atTop 4)] with N h hw hp hs hL
  have hl := zero_lt_one.trans_le h.2.1
  have hn := h.1
  change 4 ≤ log N at hL
  change log N / 3 ≤ log (low (C+1) N) at hw
  have hb : 0 < low (C+1) N := by rw [(basic h.2.1).1]; positivity
  have hz : 0 < cut C N := by unfold cut; positivity
  have ht : cut C N ≤ sqrt N := by
    rw [cut,(basic h.2.1).1,← mul_div_assoc,div_le_iff₀ (by positivity),
      Real.rpow_add_one hl.ne']
    have he := hL.trans (le_mul_of_one_le_left hl.le (Real.one_le_rpow h.2.1 hc))
    exact (mul_comm (4:ℝ) (sqrt N)).le.trans (mul_le_mul_of_nonneg_left he (sqrt_nonneg _))
  have hx : sqrt N ≤ N / cut C N := (le_div_iff₀ hz).mpr
    ((mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity)))
  have h₁ := Real.log_le_log hb (show low (C+1) N ≤ cut C N by unfold cut;linarith)
  have h₂ := Real.log_le_log (by positivity) hx
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at h₂
  refine ⟨hz,ht,(hm _ hp).2.trans ?_,Nat.le_floor ((hm _ (hs.trans hx)).2.trans ?_)⟩
  · rw [countScale,← mul_div_assoc,div_le_div_iff₀ (by linarith only [hl,hw,h₁]) hl]
    have hr := mul_le_mul_of_nonneg_left (hw.trans h₁) hb.le
    rw [cut] at hr ⊢
    linarith only [hr]
  have he : 4 * (N / cut C N) = tolerance C N * log N := by
    rw [cut,(basic h.2.1).1,tolerance,Real.rpow_add_one hl.ne']
    field_simp
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
  have hpos : 0 ≤ tolerance C N := by unfold tolerance; positivity
  rw [div_le_iff₀ (by linarith only [h₂,hl])]
  linarith only [he,mul_le_mul_of_nonneg_left h₂ hpos]

theorem tiny_loss (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ((tiny C N).card:ℝ) * cap C N ≤ 12 * PrismScale.tail N := by
  filter_upwards [ProfileSquares.asymptotics,FanTail.budget hc 267] with N hn h
  have hl := zero_lt_one.trans_le hn.2.1
  have ht : 0 ≤ tolerance C N := by unfold tolerance;positivity
  have he : C+1+(↑(267:ℕ):ℝ) = a C := by unfold a;push_cast;ring
  rw [he] at h
  have hh := (mul_le_mul (mul_le_mul_of_nonneg_left
    (show (cap C N:ℝ) ≤ tolerance C N + 1 from
      (Nat.floor_le ht).trans (le_add_of_nonneg_right zero_le_one))
    (Nat.cast_nonneg (α:=ℝ) (tiny C N).card))
    (pow_le_pow_right₀ hn.2.1 (show 2 ≤ (267:ℕ) by decide)) (by positivity)
    (by positivity)).trans h
  rw [J,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh
  rw [PrismScale.tail,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [hh]

theorem active_loss (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hs : ((active C N).card:ℝ) ≤ 24 * countScale C N) :
    ((active C N).card:ℝ)^2 ≤ 576 * PrismScale.tail N := by
  have he := zero_lt_one.trans_le hl
  have hv : countScale C N ≤ sqrt N / log N^2 := by
    rw [countScale,(basic hl).1,Real.rpow_add_one he.ne']
    field_simp
    exact Real.one_le_rpow hl hc
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (hs.trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 24))) 2).trans_eq ?_
  rw [mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg _),PrismScale.tail]
  ring

end
end CensusScale
