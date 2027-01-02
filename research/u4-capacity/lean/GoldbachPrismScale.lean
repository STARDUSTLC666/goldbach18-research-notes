import GoldbachPrismLift
import GoldbachPrismExchange

/-!
# Scales for the common range of squarefree moduli
-/

namespace PrismScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open FanScale ProfileDivisors PrismLift

def cutoff (N : ℕ) := level N ^ 4
def horizon (N : ℕ) := level N ^ 3
def tail (N : ℕ) := (N:ℝ) / (log N)^4
def budget (N : ℕ) := (N:ℝ) * log (log N) / log N
def price (C : ℝ) := 24*(C+5)
def rows (C : ℝ) (N : ℕ) := window (C+3) N
def core (C : ℝ) (N : ℕ) (A : Finset ℕ) := A.filter (fun n => n.minFac ∈ rows C N)
def above (N : ℕ) (D : Finset ℕ) := D.filter (fun p => cutoff N < p)

variable {N : ℕ} {C : ℝ}

structure Ready (C : ℝ) (N : ℕ) : Prop where
  nat : 1 ≤ N
  big : 24 ≤ log N
  twice : 1 ≤ log (log N)
  pos : 1 ≤ level N
  sieve : (cutoff N:ℝ)^2 ≤ sqrt N
  depth : log N ≤ 16*log ((level N:ℝ)+1)
  narrow : (cutoff N:ℝ) ≤ low (C+3) N
  few : (cutoff N:ℝ) ≤ tail N
  error : (cutoff N:ℝ)^3 * tolerance C N ^ 2 ≤ N * tail N
  weight : 3*N*(∑ p ∈ rows C N, (1:ℝ)/p) ≤ price C * budget N

theorem Ready.log1 (h : Ready C N) : 1 ≤ log N := by linarith only [h.big]

theorem Ready.tests (h : Ready C N) : (cutoff N:ℝ) ≤ sqrt N := by
  have hp : (1:ℝ) ≤ cutoff N := by exact_mod_cast (one_le_pow₀ (n:=4) h.pos)
  exact (le_self_pow₀ hp (by decide : (2:ℕ) ≠ 0)).trans h.sieve

theorem Ready.cancel (h : Ready C N) :
    (N:ℝ) * tail N ≤ budget N * scale N ∧ 24*tail N ≤ scale N := by
  have hp := zero_lt_one.trans_le h.log1
  have hn := h.nat
  have ht := h.twice
  unfold tail budget scale
  constructor
  · field_simp
    nlinarith only [one_le_pow₀ (n:=3) ht]
  field_simp
  nlinarith only [h.big,le_mul_of_one_le_left hp.le (one_le_pow₀ (n:=2) ht)]

theorem Ready.signs (h : Ready C N) : 0 ≤ tail N ∧ 0 ≤ budget N ∧ 0 < scale N := by
  have hn := h.nat
  have hl := zero_lt_one.trans_le h.log1
  have ht := zero_lt_one.trans_le h.twice
  unfold tail budget scale
  exact ⟨by positivity,by positivity,by positivity⟩

theorem weighted (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 3*N*(∑ p ∈ rows C N, (1:ℝ)/p) ≤ price C * budget N := by
  filter_upwards [ProfileSquares.asymptotics,CapacityUpper.lower_wide (C+3-4),
      main_weight (a:=C+3) (by positivity) (b:=2) ⟨by norm_num,le_rfl⟩,
      (grows (C+3)).eventually (eventually_gt_atTop 0)] with N hn hr hw h₀
  change log N / 3 ≤ log (low (C+3) N) at hr
  have hl := zero_lt_one.trans_le hn.2.1
  have h (p : ℕ) (hp : p ∈ rows C N) :
      log N * (1/p) ≤ 4*(log p / p) := by
    obtain ⟨h₁,_,hp⟩ := (mem_band h₀.le (sqrt_nonneg _)).mp hp
    have hi := log_le_log h₀ h₁.le
    have ht : (0:ℝ) < p := by exact_mod_cast hp.pos
    field_simp
    linarith
  have ht := sum_le_sum h
  rw [← mul_sum,← mul_sum] at ht
  have hh : log N * (∑ p ∈ rows C N, (1:ℝ)/p) ≤ 8*(C+5)*log (log N) := by
    refine ht.trans ?_
    change 4*PrimeBand.weight (low (C+3) N) (sqrt N) ≤ _
    linarith only [hw.2,hn.2.2.1]
  unfold budget price
  rw [← mul_div_assoc,le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) N)]

theorem ready (hc : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, Ready C N := by
  filter_upwards [ProfileSquares.asymptotics,weighted hc,CapacityUpper.lower_wide (C+3-4),
    (grows (C+3)).eventually (eventually_gt_atTop 0),RareCut.slow 4 1,
    CommonRows.payment hc] with N hn hw hr h₀ hsmall hpay
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  have hX := (positives hn.2.2.1).1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hX
  have hq : (cutoff N:ℝ)^2 ≤ sqrt N := by
    rw [cutoff,Nat.cast_pow,← pow_mul]
    exact level_power hp
  have ht : (cutoff N:ℝ) ≤ sqrt N := by
    have hh : (1:ℝ) ≤ cutoff N := by exact_mod_cast (one_le_pow₀ (n:=4) hX)
    exact (le_self_pow₀ hh (by decide : (2:ℕ) ≠ 0)).trans hq
  refine ⟨hp,by linarith only [hn.2.2.2.1,hn.2.2.1],hn.2.2.1,hX,hq,?_,?_,?_,?_,hw⟩
  · have he := Real.log_le_log (Real.exp_pos (log N/16)) (Nat.lt_floor_add_one _).le
    rw [Real.log_exp] at he
    unfold level
    linarith only [he]
  · change log N / 3 ≤ log (low (C+3) N) at hr
    have hy : log (level N) ≤ log N / 16 :=
      (log_le_log (zero_lt_one.trans_le hx) (Nat.floor_le
        (Real.exp_pos (log N / 16)).le)).trans_eq (Real.log_exp _)
    rw [cutoff,Nat.cast_pow,← log_le_log_iff (by positivity) h₀, Real.log_pow]
    norm_num
    linarith only [hr,hy,hl]
  · rw [one_mul] at hsmall
    rw [tail,le_div_iff₀ (by positivity)]
    exact (mul_le_mul ht hsmall (by positivity) (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _))
  have he := hpay (level N^2) (one_le_pow₀ hX) le_rfl
  rw [Nat.cast_pow,le_div_iff₀ (by positivity)] at he
  have h₁ : (level N:ℝ)^6 * tolerance C N ≤ CommonErrors.rate N := by
    linarith only [he,pow_nonneg (Nat.cast_nonneg (α:=ℝ) (level N)) 6]
  have htol : 0 ≤ tolerance C N := by unfold tolerance;positivity
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow,← pow_mul,CommonErrors.rate,div_pow,← pow_mul] at h₂
  rw [cutoff,Nat.cast_pow,← pow_mul,tail,← mul_div_assoc,← sq]
  exact h₂.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_right₀ hn.2.1 (by decide)))

end
end PrismScale
