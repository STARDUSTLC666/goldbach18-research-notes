import GoldbachBalanceVariation

/-!
# A statistic of the original row with no dependence on the exceptional set
-/

namespace BalanceRobust
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceVariation BalanceClean BalanceTail DeficitFull DeficitBudget BalanceLocal

def excess (N : ℕ) (U : Finset ℕ) (p : ℕ) := max (variation U p - 1 / log N) 0

def distance (N m : ℕ) (U : Finset ℕ) := ∑ p ∈ small N m, (excess N U p)^2

theorem compare {N : ℕ} {C : ℝ} {A U : Finset ℕ} (hl : 1 ≤ log N)
    (hu : log N * debris C N A U < U.card) {p : ℕ} (hp : p.Prime) :
    excess N U p ≤ variation (clean C N A U) p := by
  let T := clean C N A U
  have he : (T.card:ℝ) + debris C N A U = U.card := by
    unfold T clean debris
    exact_mod_cast card_sdiff_add_card_inter U (DeficitClean.omitted C N A)
  have h₀ : 0 ≤ debris C N A U := Nat.cast_nonneg _
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := (mul_nonneg h₁.le h₀).trans_lt hu
  have h₃ : debris C N A U ≤ U.card * (1 / log N) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀' h₁]
    exact hu.le
  have hi : T ⊆ U := sdiff_subset
  refine max_le ?_ (sum_nonneg fun _ _ => le_max_right _ _)
  apply le_of_mul_le_mul_left _ h₂
  change U.card * (variation U p - 1 / log N) ≤ U.card * variation T p
  linarith only [he,h₃,BalanceVariation.monotone hi hp]

theorem master {N : ℕ} {C : ℝ} {A U : Finset ℕ} (hl : 1 ≤ log N)
    (hu : log N * debris C N A U < U.card) (m : ℕ) :
    distance N m U ≤ 2 * BalanceTail.energy C N A m U := by
  rw [distance,BalanceTail.energy,BalanceTune.discrepancy,BalanceSignal.total,mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := BalanceTune.primes N m p hp
  exact (pow_le_pow_left₀ (le_max_right _ _) (compare hl hu h) 2).trans
    (BalanceVariation.bound h _)

def heavy (C : ℝ) (N : ℕ) (A : Finset ℕ) (m : ℕ) (U : Finset ℕ) :=
  U.filter fun n => ((fiber m (n % m) U).card:ℝ) ≤ log N * debris C N A (fiber m (n % m) U)

def biased (N m : ℕ) (U : Finset ℕ) :=
  U.filter fun n => 2 * threshold N ≤ distance N m (fiber m (n % m) U)

theorem splitRows {N : ℕ} (hl : 1 ≤ log N) (C : ℝ) (A : Finset ℕ) (m : ℕ) (U : Finset ℕ) :
    biased N m U ⊆ largeRows C N A m U ∪ heavy C N A m U := by
  intro n hn
  obtain ⟨hn,hd⟩ := mem_filter.mp hn
  by_cases he : ((fiber m (n % m) U).card:ℝ) ≤ log N * debris C N A (fiber m (n % m) U)
  · exact mem_union_right _ (mem_filter.mpr ⟨hn,he⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hn,by linarith only [hd,master hl (lt_of_not_ge he) m]⟩)

end
end BalanceRobust
