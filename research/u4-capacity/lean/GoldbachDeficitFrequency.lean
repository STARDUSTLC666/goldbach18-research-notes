import GoldbachDeficitMean

/-!
# At most one part in 256 of the prime moduli have four log N or more joint exceptions
-/

namespace DeficitFrequency
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitPair DeficitLower DeficitBudget DeficitTail DeficitMoment DeficitMean
  PrimeWindow

def many (N z : ℕ) (X Y : Finset ℕ) :=
  z.primesLE.filter fun p => 4 * log N ≤ (missing X Y p).card

theorem initial {N z : ℕ} {X Y : Finset ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hz : z ≤ top N) (hz' : 1 ≤ z) (ht : (z:ℝ)/2 ≤ theta z)
    (hx : deficit N 1 X < threshold N) (hy : deficit N 1 Y < threshold N) :
    let s := ∑ p ∈ z.primesLE, ((missing X Y p).card:ℝ)
    s < 16 * log (log N) * log z * z.primesLE.card ∧
    64 * s < log N * z.primesLE.card ∧
    256 * (many N z X Y).card < z.primesLE.card := by
  intro s
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hll
  have h₁ : s < 16 * log (log N) * log z * z.primesLE.card := by
    refine (DeficitMean.sum hl hll hz hz' hx hy).trans_le ?_
    linarith only [mul_le_mul_of_nonneg_left (DeficitMean.primes ht)
      (show 0 ≤ 8 * log (log N) by positivity)]
  have hz₁ : 0 < (z:ℝ) := Nat.cast_pos.mpr hz'
  have h₂ : log z ≤ ceiling N := (log_le_iff_le_exp hz₁).mpr
    ((Nat.cast_le.mpr hz).trans (Nat.floor_le (exp_pos _).le))
  have h₃ := (le_div_iff₀ (by positivity : 0 < 1024 * log (log N))).mp h₂
  have h₄ : 64 * s < log N * z.primesLE.card := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) z.primesLE.card)]
  refine ⟨h₁,h₄,?_⟩
  have hi : many N z X Y ⊆ z.primesLE := filter_subset _ _
  have h₅ := sum_le_sum fun p (hh : p ∈ many N z X Y) => (mem_filter.mp hh).2
  rw [sum_const,nsmul_eq_mul] at h₅
  have h₆ : ((many N z X Y).card:ℝ) * (4 * log N) ≤ s :=
    h₅.trans (sum_le_sum_of_subset_of_nonneg hi fun p _ _ => Nat.cast_nonneg _)
  have h₇ : 256 * ((many N z X Y).card:ℝ) < z.primesLE.card := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h₆,h₄]
  exact_mod_cast h₇

theorem all_prefixes :
    ∃ z₀ : ℕ, 1 ≤ z₀ ∧ ∀ᶠ N : ℕ in atTop, z₀ ≤ top N ∧
    ∀ X Y : Finset ℕ, deficit N 1 X < threshold N → deficit N 1 Y < threshold N →
    ∀ z : ℕ, z₀ ≤ z → z ≤ top N →
      let s := ∑ p ∈ z.primesLE, ((missing X Y p).card:ℝ)
      s < 16 * log (log N) * log z * z.primesLE.card ∧
      64 * s < log N * z.primesLE.card ∧
      256 * (many N z X Y).card < z.primesLE.card := by
  obtain ⟨z₀,hz⟩ := eventually_atTop.1 (theta_bounds.and (eventually_ge_atTop 1))
  have h₀ := (hz z₀ le_rfl).2
  refine ⟨z₀,h₀,?_⟩
  filter_upwards [grows.eventually (eventually_ge_atTop z₀),ProfileSquares.asymptotics] with N hn h
  exact ⟨hn,fun _ _ hx hy z h₁ h₂ => initial h.2.1 h.2.2.1 h₂
    (h₀.trans h₁) (hz z h₁).1.1 hx hy⟩

end
end DeficitFrequency
