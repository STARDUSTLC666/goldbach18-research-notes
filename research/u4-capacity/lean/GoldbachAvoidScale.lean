import GoldbachAvoidSieve

/-!
# Logarithmic remainder for arbitrary sets of forbidden residues
-/

namespace AvoidScale
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows

def width (N : ℕ) := exp (log N / (64 * log (log N)))
def depth (N : ℕ) := ⌊32 * log (log N)⌋₊
def primes (N : ℕ) := ⌊width N⌋₊.primesLE

theorem width_ge {N : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    1 ≤ width N := by
  have := zero_lt_one.trans_le hl
  have := zero_lt_one.trans_le hll
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem subset : ∀ᶠ N : ℕ in atTop, primes N ⊆ BranchTable.primes N := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 8)]
    with N h
  change 8 ≤ log (log N) at h
  apply PrimeWindow.nested
  apply Nat.floor_mono
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
    (by norm_num) (by linarith))

theorem lengths {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    width N ^ depth N ≤ sqrt N ∧ (log N)^14 ≤ (2:ℝ)^depth N := by
  have h₁ := zero_lt_one.trans_le hll
  have h₂ := zero_lt_one.trans_le hl
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  constructor
  · rw [width,← exp_nat_mul,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hp,Real.exp_le_exp]
    have h : (depth N:ℝ) ≤ 32 * log (log N) := Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    field_simp
    ring
  have h : 32 * log (log N) < (depth N:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith only [h,hll,mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by
    linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (depth N))]

theorem roots {N : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hx : (log N)^5 ≤ level N) : (log N)^14 ≤ sqrt N := by
  refine (pow_le_pow_right₀ hl (show 14 ≤ 5*8 by decide)).trans ?_
  rw [pow_mul]
  exact (pow_le_pow_left₀ (zero_le_one.trans (one_le_pow₀ hl)) hx 8).trans (level_power hn)

theorem small :
    ∀ᶠ N : ℕ in atTop, ∀ R : Table, (∀ p ∈ primes N, R p ⊆ range p) →
      4 * log (log N) ≤ mass (primes N) R → mass (primes N) R ≤ 5 * log (log N) →
      ((left N (primes N) R 1 0).card:ℝ) ≤ 3 * SliceTail.err N := by
  filter_upwards [ProfileSquares.asymptotics,ClassParameters.levels] with N h hv
  intro R hr hlo hhi
  obtain ⟨hn,hl,hll,_⟩ := h
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le hll
  have hY := width_ge hl hll
  have hp (p : ℕ) (h : p ∈ primes N) :
      p.Prime ∧ (p:ℝ) ≤ width N ∧ R p ⊆ range p :=
    ⟨(Nat.mem_primesLE.mp h).2,(Nat.cast_le.mpr (Nat.mem_primesLE.mp h).1).trans
      (Nat.floor_le (zero_le_one.trans hY)),hr p h⟩
  refine (AvoidSieve.upper N hY hp (depth N)).trans ?_
  have ha : exp (-mass (primes N) R) ≤ ((log N)^4)⁻¹ := by
    rw [exp_neg,← exp_log (pow_pos h₁ 4),log_pow]
    exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr (by push_cast; exact hlo))
  have hb : exp (2*mass (primes N) R) ≤ (log N)^10 := by
    rw [← exp_log (pow_pos h₁ 10),log_pow,exp_le_exp]
    push_cast
    linarith
  obtain ⟨hx,hd⟩ := lengths hn hl hll
  have hc := roots hn hl hv.2.2.1
  have h₃ : (log N)^10 * ((N:ℝ)/2^depth N) ≤ SliceTail.err N := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
      (Nat.cast_nonneg N) (by positivity) hd) (by positivity)).trans_eq ?_
    unfold SliceTail.err
    field_simp
  have h₄ : (log N)^10 * width N ^ depth N ≤ SliceTail.err N := by
    rw [SliceTail.err,le_div_iff₀ (by positivity)]
    rw [mul_right_comm,← pow_add]
    exact (mul_le_mul hc hx (pow_nonneg (zero_le_one.trans hY) _) (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Nat.cast_nonneg _))
  have h₅ : (N:ℝ) * exp (-mass (primes N) R) ≤ SliceTail.err N := by
    rw [SliceTail.err,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
  refine (add_le_add h₅ (mul_le_mul_of_nonneg_right hb (by positivity))).trans ?_
  rw [mul_add]
  linarith only [h₃,h₄]

end
end AvoidScale
