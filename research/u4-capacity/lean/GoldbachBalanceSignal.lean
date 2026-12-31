import GoldbachBalanceVariance

/-!
# An additive statistic with empirical mean equal to the full discrepancy
-/

namespace BalanceSignal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceLocal BalanceVariance PrimeFamilies
open ProductScarce (size)

def signal (U : Finset ℕ) (p n : ℕ) :=
  if n % p = 0 then (0:ℝ) else centered U p (n % p)
def statistic (B U : Finset ℕ) (n : ℕ) := ∑ p ∈ B, signal U p n
def total (B U : Finset ℕ) := ∑ p ∈ B, energy U p

theorem nonneg {B : Finset ℕ} (hg : good B) (U : Finset ℕ) : 0 ≤ total B U :=
  sum_nonneg fun p hp => energy_nn (hg p hp) U

theorem periodic (U : Finset ℕ) (p : ℕ) : PeriodicAt p (signal U p) := by
  intro n k h
  unfold signal
  rw [show n % p = k % p from h]

theorem bounded {p : ℕ} (hp : p.Prime) (U : Finset ℕ) (n : ℕ) :
    |signal U p n| ≤ 2 := by
  unfold signal
  split
  · norm_num
  exact size_bound hp _ _

theorem local_sum {U : Finset ℕ} {p : ℕ} (hp : p.Prime) (h : ∀ n ∈ U, ¬p ∣ n) :
    ∑ n ∈ U, signal U p n = U.card * energy U p := by
  rcases eq_empty_or_nonempty U with hU|hU
  · simp [hU]
  have hc : (U.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr hU)).ne'
  have hm (n : ℕ) (hn : n ∈ U) : n % p ∈ units p :=
    mem_erase.mpr ⟨fun e => h _ hn (Nat.dvd_of_mod_eq_zero e),mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
  have he (r : ℕ) (_hr : r ∈ units p) :
      ∑ n ∈ U.filter (fun n => n % p = r), raw U p (n % p) =
        U.card * (observed U p r * raw U p r) := by
    rw [← mul_assoc,observed,mul_div_cancel₀ _ hc]
    have h₁ (n : ℕ) (h' : n ∈ U.filter (fun n => n % p = r)) : raw U p (n % p) = raw U p r :=
      congrArg (raw U p) (mem_filter.mp h').2
    rw [sum_congr rfl h₁,sum_const,nsmul_eq_mul]
    rfl
  have ha (n : ℕ) (hn : n ∈ U) : signal U p n = raw U p (n % p) - avg p (raw U p) :=
    ite_eq_right (mem_erase.mp (hm n hn)).1
  rw [sum_congr rfl ha,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← sum_fiberwise_of_maps_to (g:=fun n => n % p) hm,sum_congr rfl he,← mul_sum,
    ← mul_sub,dual_avg hp]

theorem average {B U : Finset ℕ} (hg : good B) (h : ∀ n ∈ U, ∀ p ∈ B, ¬p ∣ n) :
    ∑ n ∈ U, statistic B U n = U.card * total B U := by
  unfold statistic total
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun p hp => local_sum (hg p hp) fun n hn => h n hn p hp

end
end BalanceSignal
