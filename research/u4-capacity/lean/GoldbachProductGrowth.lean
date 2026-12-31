import GoldbachProductPersist

/-!
# Exponential lower bounds with a fixed or a growing number of exceptions
-/

namespace ProductGrowth
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductPersist ProductThreshold PeelLoss PairedAsymptotic

def number (C : ℝ) (N b k : ℕ) (S A : Finset ℕ) :=
  ((throughout N b k (start C N S A)).card:ℝ)

theorem two {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b : ℕ, constant C b * scale N < S.card →
    exp (sqrt (log N / log (log N))/2048 - 1) < number C N b 2 S A + 1 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [many hc,(Real.tendsto_log_atTop.comp hg).eventually
    (eventually_ge_atTop 20)] with N h hll
  intro D A hs ht S hS b hb
  let r := number C N b 2 S A
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hh : 0 < (r+1) := by positivity
  have hh' := Real.log_nonneg (show 1 ≤ r+1 by linarith)
  have hu := (h D A hs ht S hS b hb 2 (by decide) (by norm_num; exact hll)).2
  rw [show 2-1 = (1:ℕ) by decide,pow_one] at hu
  have hx : sqrt (log N / log (log N)) < 2048 * (1 + log (r+1)) :=
    (Real.sqrt_lt' (by positivity)).mpr hu
  apply (Real.lt_log_iff_exp_lt hh).mp
  linarith only [hx]

theorem algebra {L M : ℝ} {k : ℕ} (hL : 0 < L) (hl : 1 ≤ log L) (hk : 1 ≤ k)
    (hk' : log L ≤ 20*(k:ℝ)) (hM : 0 ≤ M)
    (h : (L/log L)^(k-1) < M^k) : L/log L / exp 20 < M := by
  have hp := zero_lt_one.trans_le hl
  have he : L/log L ≤ exp 20 ^ k := by
    rw [← exp_nat_mul]
    exact (div_le_self hL.le hl).trans ((Real.exp_log hL).symm.trans_le
      (Real.exp_le_exp.mpr (by linarith)))
  have hu : (L/log L/exp 20)^k ≤ (L/log L)^(k-1) := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    rw [← pow_succ,Nat.sub_add_cancel hk]
  exact lt_of_not_ge fun h' => (hu.trans_lt h).not_ge (pow_le_pow_left₀ hM h' k)

def width (N : ℕ) := ⌊log (log N)/10⌋₊

theorem growing {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b : ℕ, constant C b * scale N < S.card →
    exp (log N/log (log N)/exp 20/2048 - 1) < number C N b (width N) S A + 1 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [many hc,ProfileSquares.asymptotics,
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 20)] with N h hn hll
  intro D A hs ht S hS b hb
  change 20 ≤ log (log N) at hll
  let k := width N
  have hk : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
  have hk₁ : (k:ℝ) ≤ log (log N)/10 := Nat.floor_le (by linarith)
  have hk₂ : log (log N)/10 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  let r := number C N b k S A
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hh : 0 < (r+1) := by positivity
  have hh' := Real.log_nonneg (show 1 ≤ r+1 by linarith)
  have hu := (h D A hs ht S hS b hb k hk (by linarith)).2
  have hx := algebra (zero_lt_one.trans_le hn.2.1) hn.2.2.1 hk (by linarith)
    (show 0 ≤ 2048*(1+log (r+1)) by positivity) hu
  apply (Real.lt_log_iff_exp_lt hh).mp
  linarith only [hx]

end
end ProductGrowth
