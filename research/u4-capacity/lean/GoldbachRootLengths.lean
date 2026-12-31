import GoldbachPackingSelection

/-!
# Arithmetic size and overlap bounds up to the square-root endpoint
-/

namespace RootLengths
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DivisorMoments

def moduli (N : ℕ) := Icc 1 ⌊sqrt N⌋₊
def repetitions (N : ℕ) := exp (log N / 6)

theorem size (N : ℕ) : (moduli N).card = ⌊sqrt N⌋₊ := by simp [moduli]

theorem valid {N q : ℕ} (hq : q ∈ moduli N) : 1 ≤ q ∧ (q:ℝ) ≤ sqrt N :=
  ⟨(mem_Icc.mp hq).1,(Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (sqrt_nonneg _))⟩

theorem tau_bound :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc 1 N, tau x ≤ repetitions N := by
  filter_upwards [ProfileSquares.asymptotics] with N h
  intro x hx
  have h₁ := (single_le_sum (f:=fun t => tau t ^ 8)
    (fun i _ => pow_nonneg (tau_pos i) _) hx).trans (moment_bound 8 N h.1)
  have hl := h.2.1
  have he := h.2.2.1
  have ht := h.2.2.2.1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.1
  have hp : 0 < tau x := Nat.cast_pos.mpr (card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(show 0 < x from (mem_Icc.mp hx).1).ne'⟩⟩)
  have h₂ : log (1+log N) ≤ 1 + log (log N) := by
    have hu : log (1+log N) ≤ log (2 * log N) :=
      log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by positivity) (by positivity)] at hu
    linarith only [hu,Real.log_two_lt_d9]
  have h₃ := log_le_log (by positivity) h₁
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at h₃
  norm_num at h₃
  rw [repetitions,← Real.log_le_log_iff hp (exp_pos _),Real.log_exp]
  linarith only [h₂,h₃,he,ht]

theorem overlap :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → ∀ d ∈ D, ∀ a ∈ A,
    (((moduli N).filter fun q => d ≡ a [MOD q]).card:ℝ) ≤ repetitions N := by
  filter_upwards [tau_bound] with N h
  intro D A hs d hd a ha
  obtain ⟨hdp,hdN⟩ := hs.1 d hd
  obtain ⟨_,haN,hap⟩ := hs.2.1 a ha
  have hne : d ≠ a := by rintro rfl; contradiction
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · refine le_trans ?_ (h (a-d) (mem_Icc.mpr ⟨by omega,by omega⟩))
    refine Nat.cast_le.mpr (card_le_card fun q hq => ?_)
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hlt.le).mp (mem_filter.mp hq).2,by omega⟩
  · refine le_trans ?_ (h (d-a) (mem_Icc.mpr ⟨by omega,by omega⟩))
    refine Nat.cast_le.mpr (card_le_card fun q hq => ?_)
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hlt.le).mp
      (Nat.ModEq.symm (mem_filter.mp hq).2),by omega⟩

theorem margin :
    ∀ᶠ N : ℕ in atTop, 20 * (moduli N).card * ((N:ℝ) * repetitions N)^2 ≤
      ((LongPacking.list N).card * unitError N)^2 := by
  filter_upwards [ProfileSquares.asymptotics] with N h
  have hl := h.2.1
  have he := h.2.2.1
  have ht := h.2.2.2.1
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (positives he).1
  have h₂ : 2 ≤ exp (log N / 16) := by
    rw [← Real.log_le_log_iff (by norm_num) (exp_pos _),Real.log_exp]
    linarith only [Real.log_two_lt_d9,he,ht]
  have h₃ : log N / 16 - 1 ≤ log (level N) := by
    simpa only [level,Real.log_exp] using (PrimeBand.log_floor h₂).1
  have h₄ : log 20 ≤ 19 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20)]
  have hu : ((moduli N).card:ℝ) ≤ sqrt N := by rw [size]; exact Nat.floor_le (sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (by norm_num : (0:ℝ) ≤ 20)) (sq_nonneg ((N:ℝ) * repetitions N))).trans ?_
  rw [LongPacking.size,LongPacking.width,Nat.cast_pow,unitError,repetitions,
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt (by positivity),Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_pow]
  norm_num
  linarith only [h₃,h₄,he,ht]

end
end RootLengths
