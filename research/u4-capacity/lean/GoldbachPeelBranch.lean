import GoldbachPeelPrice

/-!
# Extension counts in any occupied row of the stable subset
-/

namespace PeelBranch
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BranchTable BranchPrune FreeCoverage FreeRich FreeMain MaskCapacity
  EulerBounds PrimeFamilies PeelUniform DivisorMoments
open MarkedUniform (levelZ)

def price (b : ℕ) : ℝ := min (2^(b+2)) (16*(1+log ((b+2:ℕ):ℝ)))

def widthCost (C : ℝ) (b : ℕ) := 2*(coeff C * price b + 12)

theorem positive {C : ℝ} (hc : 0 ≤ C) (b : ℕ) : 0 < widthCost C b := by
  have := Real.log_natCast_nonneg (b+2)
  have := coeff_pos hc
  unfold widthCost price
  positivity

theorem tiny {N : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    SliceTail.err N ≤ base N := by
  have h := zero_lt_one.trans_le hl
  have h₁ := one_le_mul_of_one_le_of_one_le hll hl
  unfold SliceTail.err base
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) N)]

theorem prime_row {C : ℝ} {N p n : ℕ} {S T : Finset ℕ}
    (hz : 1 ≤ levelZ N) (hz' : levelZ N ^ 2 ≤ level N) (hl : 2 ≤ log N)
    (hu : controlled C N S) (hs : rough (levelZ N) S)
    (hp : p ∈ primes N) (hi : T ⊆ row p S (n % p)) :
    (p.totient:ℝ)*T.card ≤ coeff C * base N * E (charged N p T) + 10*SliceTail.err N := by
  have hpr := prime hp
  have hτ : tau p ≤ (log N)^22 := by
    have he : tau p = 2 := by
      simp [tau,hpr.divisors,hpr.ne_one.symm]
    rw [he]
    exact hl.trans (le_self_pow₀ (by linarith) (by decide))
  exact hu p (BranchTable.subset hz hz' (mem_insert_of_mem hp)) hτ _
    (mem_range.mpr (Nat.mod_lt n hpr.pos)) T hi
    (fun _ h => hs _ (mem_filter.mp (hi h)).1)

theorem twice {p : ℕ} (hp : p.Prime) : (p:ℝ) ≤ 2 * p.totient := by
  rw [Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one]
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith

theorem as_row (p n : ℕ) (S : Finset ℕ) :
    population S p n = row p S (n % p) := by
  ext x
  simp only [row,population,mem_filter]
  rfl

theorem charge_limit {N b p y : ℕ} {T S : Finset ℕ}
    (hn : 1 ≤ N) (hh : (nextPrimes N S p y).card ≤ b)
    (ht : ∀ q ∈ N.primesLE, full T q → abundant (quota N p) (population S p y) q)
    (hp : p ∈ primes N) :
    E (charged N p T) ≤ price b := by
  have hu : charged N p T ⊆ insert 2 (insert p (nextPrimes N S p y)) := by
    intro q hq
    obtain ⟨hq,hpay⟩ := mem_filter.mp hq
    have hq' := prime (N:=N) hq
    by_cases h₂ : q = 2
    · exact mem_insert.mpr (Or.inl h₂)
    by_cases he : q = p
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl he))
    have hf := (hpay.resolve_left h₂).resolve_left
      (fun hd => he ((Nat.prime_dvd_prime_iff_eq hq' (prime hp)).mp hd))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨hq,he,h₂,ht q (PrimeWindow.nested (FreeComplete.cutoff_le hn) hq) hf⟩))
  have hg : good (charged N p T) := fun _ h => prime (N:=N) (mem_filter.mp h).1
  have hc : (charged N p T).card ≤ b+2 := by
    have h₁ := (card_le_card hu).trans (card_insert_le _ _)
    have h₂ := card_insert_le p (nextPrimes N S p y)
    omega
  exact le_min (BranchPrice.bounded hg hc) (PeelPrice.product hg (by omega) hc)

end
end PeelBranch
