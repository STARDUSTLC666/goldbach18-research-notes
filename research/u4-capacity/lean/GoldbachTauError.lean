import GoldbachTauPowers

/-!
# Large square divisors and the discarded rows are negligible for each fixed moment
-/

namespace TauError
open Filter Finset Real DivisorMoments CleanRows MaskCapacity PrimeOutliers PrimePrefix TauPowers
open scoped Classical
noncomputable section

def limit (a N : ℕ) := ⌊(log N)^4 * (log N)^a⌋₊

theorem limit_bound (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, (limit a N)^2 ≤ short N ∧
      (log N)^4 * (log N)^a ≤ 2 * limit a N ∧ 1 ≤ limit a N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu : Tendsto (fun N : ℕ => log (log N) / log N) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp hg
  filter_upwards [hu.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(64*(4+a)))),
    hg.eventually (eventually_ge_atTop 2)] with N h hl
  change 2 ≤ log N at hl
  have hl' : 1 ≤ log N := by linarith
  have hp := zero_lt_one.trans_le hl'
  have hx := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=4) hl') (one_le_pow₀ (n:=a) hl')
  have ht : 1 ≤ limit a N := Nat.le_floor (by rw [Nat.cast_one]; exact hx)
  have ht' : (1:ℝ) ≤ limit a N := by exact_mod_cast ht
  have hc : (log N)^4 * (log N)^a < (limit a N:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨?_,by linarith only [ht',hc],ht⟩
  have hh := (div_lt_div_iff₀ hp (by positivity : 0 < (64:ℝ)*(4+a))).mp h
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hx)) 2).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (exp_pos _),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp]
  norm_num
  linarith only [hh]

theorem discard {N a : ℕ} {S : Finset ℕ} (hn : 1 ≤ N) (hl : 0 < log N)
    (hs : ∀ n ∈ S, n < N) (h : (log N)^4 * (log N)^a ≤ 2 * limit a N)
    (ht : 1 ≤ limit a N) :
    ((S \ small N (limit a N) S).card:ℝ) ≤ loss N / (log N)^a := by
  have hc : (S \ small N (limit a N) S).card ≤
      ((Icc 1 N).filter (ProfileSquares.bad (limit a N))).card := by
    apply card_le_card_of_injOn (fun n => N-n)
    · intro n hm
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hs _ ha),Nat.sub_le _ _⟩,
        Classical.byContradiction fun hv => hb (mem_filter.mpr ⟨ha,hv⟩)⟩
    intro i hi j hj he
    have h₁ := hs i (Finset.mem_sdiff.mp hi).1
    have h₂ := hs j (Finset.mem_sdiff.mp hj).1
    change N-i = N-j at he
    omega
  refine (Nat.cast_le.mpr hc).trans ((ProfileSquares.squares hn ht).trans ?_)
  have hp : (0:ℝ) < limit a N := by exact_mod_cast ht
  unfold loss
  rw [div_div,div_le_div_iff₀ hp (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hp.le]

theorem remove {N k : ℕ} {s : ℝ} (hn : 1 ≤ N) (hl : 2 ≤ log N)
    (hll : 1 ≤ log (log N)) (hk : 2*s ≤ k) {R : Finset ℕ}
    (hr : ∀ n ∈ R, n < N) (hc : (R.card:ℝ) ≤ loss N / (log N)^power k) :
    ∑ n ∈ R, mass s (N-n) ≤ 4 * volume N := by
  refine PrimeOutliers.remove hn hl hll (f:=mass s) ?_ hr hc
  intro i hi _
  have hu := lower hi
  have ht := zero_lt_one.trans_le hu
  rw [mass,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_exp,
    Real.log_pow]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hk (Real.log_nonneg hu)]

end
end TauError
