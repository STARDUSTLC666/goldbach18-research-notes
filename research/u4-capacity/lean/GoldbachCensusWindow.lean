import GoldbachCensusScale

/-!
# A band of prime rows with more than double the principal allowance
-/

namespace CensusWindow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale CensusScale

def left (C : ℝ) (N : ℕ) := low (C+1) N / 4096
def right (C : ℝ) (N : ℕ) := low (C+1) N / 32
def top (C : ℝ) (N : ℕ) := (N:ℝ)/(2*right C N)
def dense (C : ℝ) (N : ℕ) := band (left C N) (right C N)
def mates (C : ℝ) (N : ℕ) := band (sqrt N) (top C N)

structure Ready (C : ℝ) (N : ℕ) : Prop where
  nat : 1 ≤ N
  hl : 4096 ≤ log N
  low_pos : 0 < bottom C N
  cut : bottom C N ≤ left C N
  rising : log N / 3 ≤ log (bottom C N)
  ratio : 2 * right C N ≤ sqrt N
  pnt : ∀ x : ℝ, bottom C N ≤ x →
    x/(2*log x) ≤ (primes x).card ∧ ((primes x).card:ℝ) ≤ 2*x/log x

variable {C : ℝ} {N : ℕ}

theorem ready (hc : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, Ready C N := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 pi_bounds
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.grow.eventually
    (eventually_ge_atTop 4096),(grows (a C)).eventually (eventually_ge_atTop K),
    CapacityUpper.lower_wide (a C-4)] with N hn hL hM hr
  change 4096 ≤ log N at hL
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  refine ⟨hp,hL,?_,?_,hr,?_,fun x hx => hK x (hM.trans hx)⟩
  · rw [bottom,(basic hn.2.1).1];positivity
  · have hu : 4096 ≤ log N^(267:ℕ) :=
      hL.trans (le_self_pow₀ hn.2.1 (by decide : (267:ℕ) ≠ 0))
    rw [bottom,left,(basic hn.2.1).1,(basic hn.2.1).1,
      show a C = (C+1)+(↑(267:ℕ):ℝ) by unfold a;push_cast;ring,Real.rpow_add_natCast hl.ne']
    field_simp
    linarith only [hu]
  have hh := (FanScale.cut (show 0 ≤ C+1 by positivity) hn.2.1).1
  unfold right
  linarith only [hh,sqrt_nonneg (N:ℝ)]

theorem Ready.pos (h : Ready C N) : 0 < left C N := h.low_pos.trans_le h.cut

theorem Ready.log1 (h : Ready C N) : 1 ≤ log N := by linarith only [h.hl]

theorem Ready.compare (h : Ready C N) : left C N ≤ right C N := by
  have hp := h.pos
  unfold left at hp ⊢
  unfold right
  linarith only [hp]

theorem Ready.range (h : Ready C N) : right C N ≤ sqrt N :=
  by linarith only [h.ratio,sqrt_nonneg (N:ℝ)]

theorem Ready.large (h : Ready C N) : sqrt N ≤ top C N ∧ top C N ≤ N := by
  have hr := h.pos.trans_le h.compare
  have ht := Real.log_le_log h.low_pos (h.cut.trans h.compare)
  have hw : 1 ≤ right C N := by
    by_contra! he
    have hm := Real.log_lt_log hr he
    rw [Real.log_one] at hm
    linarith only [hm,ht,h.rising,h.hl]
  rw [top]
  exact ⟨(le_div_iff₀ (by positivity : 0 < 2*right C N)).mpr
    ((mul_le_mul_of_nonneg_left h.ratio (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))),
    div_le_self (Nat.cast_nonneg _) (by linarith only [hw])⟩

theorem identity (hn : 1 ≤ N) (hl : 1 ≤ log N) :
    countScale C N * tolerance C N = J N ∧
    (N:ℝ)/left C N = 4096*tolerance C N*log N ∧
    top C N = 16*tolerance C N*log N := by
  have h := zero_lt_one.trans_le hl
  have he := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  rw [countScale,J,left,top,right,(basic hl).1,tolerance,Real.rpow_add_one h.ne']
  constructor
  · field_simp
    exact he
  constructor <;> field_simp <;> nlinarith only [he]

end
end CensusWindow
