import GoldbachDeficitAlternative

/-!
# Unweighted mean number of exceptional nonzero residues on every sufficiently long initial interval of primes
-/

namespace DeficitMean
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitPair DeficitLower DeficitBudget DeficitMass DeficitTail DeficitMoment
  PrimeFamilies PrimeWindow

def top (N : ℕ) := ⌊exp (ceiling N)⌋₊

theorem grows : Tendsto top atTop atTop := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : Tendsto (fun N : ℕ => log (log N) / log N) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp hg
  apply tendsto_atTop.2
  intro k
  have hk : (0:ℝ) < 1024 * ((k:ℝ)+1) := by positivity
  filter_upwards [ProfileSquares.asymptotics,h.eventually
    (gt_mem_nhds (one_div_pos.mpr hk))] with N hN hn
  have hl := zero_lt_one.trans_le hN.2.1
  have hll := zero_lt_one.trans_le hN.2.2.1
  have h₁ := (div_lt_div_iff₀ hl hk).mp hn
  have h₂ : (k:ℝ) + 1 < ceiling N := (lt_div_iff₀ (by positivity : 0 < 1024*log (log N))).mpr
    (by linarith only [h₁])
  exact Nat.le_floor (by linarith only [h₂,add_one_le_exp (ceiling N)] : (k:ℝ) ≤ exp (ceiling N))

theorem subset {N z : ℕ} (hll : 1 ≤ log (log N)) (hz : z ≤ top N) :
    z.primesLE ⊆ both N 1 1 := by
  intro p hp
  obtain ⟨hp,hpr⟩ := Nat.mem_primesLE.mp hp
  have hi : p ∈ small N 1 := (DeficitBudget.mem hll).mpr
    ⟨hpr,fun h => hpr.ne_one (Nat.eq_one_of_dvd_one h),
      (Nat.cast_le.mpr (hp.trans hz)).trans (Nat.floor_le (exp_pos _).le)⟩
  exact mem_inter.mpr ⟨hi,hi⟩

theorem sum {N z : ℕ} {X Y : Finset ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hz : z ≤ top N) (hz' : 1 ≤ z) (hx : deficit N 1 X < threshold N)
    (hy : deficit N 1 Y < threshold N) :
    ∑ p ∈ z.primesLE, ((missing X Y p).card:ℝ) < 8 * log (log N) * z := by
  have hg : good (both N 1 1) :=
    (ClassLift.good_others _ _).sub (inter_subset_left.trans (filter_subset _ _))
  have hi := subset hll hz
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hll
  have hw := log_le_log (div_pos hp hq) (div_le_self hp.le hll)
  have h₁ : total z.primesLE (missing X Y) ≤ total (both N 1 1) (missing X Y) := by
    refine sum_le_sum_of_subset_of_nonneg hi fun p h _ => ?_
    have ht : 1 < (p:ℝ) := by exact_mod_cast (hg p h).one_lt
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have h₂ : total z.primesLE (missing X Y) < 8 * log (log N) :=
    h₁.trans_lt ((union_bound hx hy).trans_le (by unfold threshold; linarith))
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h₂ (Nat.cast_pos.mpr hz'))
  rw [total,sum_mul]
  refine sum_le_sum fun p h => ?_
  have ht : 1 < (p:ℝ) := by exact_mod_cast (hg p (hi h)).one_lt
  have h₃ : (p:ℝ) ≤ z := Nat.cast_le.mpr (Nat.mem_primesLE.mp h).1
  rw [share,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem primes {z : ℕ} (h : (z:ℝ)/2 ≤ theta z) :
    (z:ℝ) ≤ 2 * (z.primesLE.card:ℝ) * log z := by
  have hh := sum_le_sum fun p (hp : p ∈ z.primesLE) =>
    log_le_log (Nat.cast_pos.mpr (Nat.mem_primesLE.mp hp).2.pos) (Nat.cast_le.mpr (Nat.mem_primesLE.mp hp).1)
  rw [sum_const,nsmul_eq_mul] at hh
  unfold theta at h
  linarith only [hh,h]

end
end DeficitMean
