import GoldbachRelayGate

/-!
# The size of the common subfamily at square-root accuracy
-/

namespace RelayRate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

open FanScale RelayGate

def width (N : ℕ) := (N:ℝ)*log (log N)^3 / log N^4
def length (a : ℝ) (N : ℕ) := ⌈a^2*width N⌉₊
def stepSize (a : ℝ) (N : ℕ) := log N^2 / (a*sqrt N*log (log N))
def tilt (a : ℝ) (N : ℕ) := a*log N / sqrt N
def factor (C : ℝ) := 4*(C+1)+1
def param (C ε : ℝ) := (16*factor C+11)/ε

variable {N : ℕ} {C a H ε : ℝ}

theorem identity (hl : 1 ≤ log N) : width N = FanBudget.rate N * scale N := by
  unfold width FanBudget.rate scale
  field_simp

theorem many (hn : 0 < N) (hl : 0 < log N) (hu : 0 < log (log N)) (ha : 0 < a) :
    log (log N) ≤ stepSize a N ^ 2 * length a N := by
  have he : stepSize a N ^ 2 * (a^2*width N) = log (log N) := by
    rw [stepSize,width,div_pow,mul_pow,mul_pow (a:ℝ) (sqrt N),sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  exact he.symm.le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (sq_nonneg _))

theorem small (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 2*stepSize a N ≤ 1 ∧ 16*tilt a N ≤ 1 := by
  filter_upwards [ProfileSquares.asymptotics,RareCut.slow 2 (2/a),RareCut.slow 1 (16*a)]
    with N hn h₁ h₂
  have hu := hn.2.2.1
  have hp := hn.1
  have he := zero_lt_one.trans_le hu
  have hs : 0 < sqrt (N:ℝ) := by positivity
  constructor
  · rw [stepSize,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    rw [div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm (sqrt N)] at h₁
    exact h₁.trans (le_mul_of_one_le_right (by positivity) hu)
  rw [tilt,← mul_div_assoc,div_le_iff₀ hs,one_mul,← mul_assoc]
  rwa [pow_one] at h₂

theorem charges (hn : 0 < N) (hl : 0 < log N) (hu : 0 < log (log N))
    (ha : 0 < a) (h : 32*a^2*H*log (log N) ≤ log N) :
    16*(H*V N)*stepSize a N + RelayRound.cost N (tilt a N) (H*V N) ≤
      (16*H+11)/a * sqrt N := by
  have hs : 0 < sqrt (N:ℝ) := by positivity
  have ht : 0 < tilt a N := by unfold tilt;positivity
  have h₁ : 16*(H*V N)*stepSize a N = (16*H)/a * sqrt N := by
    unfold V J stepSize
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  have h₂ : tilt a N ^ 2 * (H*V N) = a^2 * H * log (log N) := by
    rw [tilt,div_pow,sq_sqrt (Nat.cast_nonneg _),V,J]
    field_simp
  have h₃ : (11/a * sqrt N)*tilt a N = 11*log N := by unfold tilt;field_simp
  rw [h₁,add_div,add_mul]
  apply add_le_add le_rfl
  rw [RelayRound.cost,div_le_iff₀ ht,h₃,mul_assoc 32,h₂]
  linarith only [h]

theorem main (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ I, Budget N (length (param C ε) N) I ∧
      Covers N (tolerance C N) (ε*sqrt N) I := by
  let H := factor C
  let a := param C ε
  have hh : 1 ≤ H := by unfold H factor;linarith
  have hpos : 0 < H := zero_lt_one.trans_le hh
  have ha : 0 < a := div_pos (by change 0 < 16*H+11;positivity) he
  have hc' : 4*(C+1) < H := by unfold H factor;linarith
  filter_upwards [eventually_ge_atTop 2,ProfileSquares.asymptotics,small ha,
    FanGlobal.sharp hc hc',TwistLevels.logpower 1 (32*a^2*H)] with N hn hs hq hfan hm
  have hN := hs.1
  have hL := zero_lt_one.trans_le hs.2.1
  have hu := zero_lt_one.trans_le hs.2.2.1
  have hv : J N ≤ H*V N := by
    have hj := (FanScale.positive hN hs.2.1).le
    have hjv : J N ≤ V N := le_mul_of_one_le_left hj hs.2.2.1
    exact hjv.trans (le_mul_of_one_le_left (hj.trans hjv) hh)
  change 32*a^2*H*log (log N)^1 ≤ log N at hm
  rw [pow_one] at hm
  have hpay := charges hN hL hu ha hm
  have eq : (16*H+11)/a = ε := by
    change (16*H+11)/((16*H+11)/ε) = ε
    field_simp
  rw [eq] at hpay
  refine RelayGate.finite hn hL hs.2.2.1 hv (many hN hL hu ha)
    (by unfold stepSize;positivity) hq.1 (by unfold tilt;positivity) hq.2
    (by unfold tolerance;positivity) hpay ?_
  intro D A hs hp
  obtain ⟨h₁,h₂⟩ := hfan D A hs hp.pass A (Subset.refl _)
  rw [hs.2.2.1]
  linarith only [h₁,h₂]

end
end RelayRate
