import GoldbachSparseRounds

/-!
# A common domain with few unbalanced additions in each two-prime cell
-/

namespace SparseBalanced
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open CommonErrors LocalTransfer DivisorMoments BranchPrune BranchTable
  SparseFamily SparseRounds PairedAsymptotic FreeThreshold
open MarkedUniform (levelZ)

def blockedSet (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  high N (fun n => 4*flag (abandoned C N A) n)

theorem small {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((blockedSet C N A).card:ℝ) ≤ unitError N := by
  filter_upwards [max_bound,omitted hc,ProfileSquares.asymptotics] with N hw ho h
  intro D A hs ht
  let R := abandoned C N A
  have hh : ∑ n ∈ range N, flag R n ^ 2 ≤ (R.card:ℝ) := by
    simp only [flag,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  apply hw
  simp only [mul_pow,← mul_sum]
  have := zero_lt_one.trans_le h.2.1
  refine (mul_le_mul_of_nonneg_left (hh.trans (ho D A hs ht)) (by norm_num : (0:ℝ) ≤ 4^2)).trans ?_
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Nat.cast_nonneg _)) (by positivity)

theorem tau_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    tau (p*q) ≤ 4 := by
  refine (submult p q).trans ?_
  simp [tau,hp.divisors,hq.divisors,hp.ne_one.symm,hq.ne_one.symm]
  norm_num

theorem quota_lower {N p q : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hp : p.Prime) (hq : q.Prime) : rate N / (p*q:ℕ) ≤ quota N p q := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq.one_lt
  have h₁ := zero_lt_one.trans_le hl
  have h₂ := zero_lt_one.trans_le hll
  rw [Nat.cast_mul,quota,show MaskCapacity.base N / log (log N) = rate N by
    unfold MaskCapacity.base rate; field_simp,← div_eq_mul_inv,← div_eq_mul_inv,show rate N / ((p:ℝ)-1) / ((q:ℝ)-1) = rate N / (((p:ℝ)-1)*((q:ℝ)-1)) by field_simp]
  have hr : 0 ≤ rate N := by unfold rate; positivity
  exact div_le_div_of_nonneg_left hr (by positivity)
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity))

theorem protected_row {C : ℝ} {N p q d : ℕ} {D A : Finset ℕ}
    (hs : Shape N D A) (hd : d ∈ D) (hgood : d ∉ blockedSet C N A)
    (hl : 2 ≤ log N) (hll : 1 ≤ log (log N)) (hp : p ∈ primes N) (hq : q ∈ primes N)
    (hx : ExplicitCertificates.cutoff N ≤ level N) :
    4*((slice (p*q) d (abandoned C N A)).card:ℝ) ≤ quota N p q := by
  have h₁ : p*q ≤ level N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((Nat.mem_primesLE.mp hp).1.trans hx)
      ((Nat.mem_primesLE.mp hq).1.trans hx)
  have hl' : 1 ≤ log N := by linarith
  have h₂ : tau (p*q) ≤ log N ^ 22 := by
    refine (tau_product (prime hp) (prime hq)).trans ?_
    exact (show (4:ℝ) ≤ 2^2 by norm_num).trans ((pow_le_pow_left₀ (by norm_num) hl 2).trans
      (pow_le_pow_right₀ hl' (by decide)))
  have hw := CommonErrors.safe (hs.1 d hd).2 hgood
    (Nat.mul_pos (prime hp).pos (prime hq).pos) h₁ h₂
  let R := abandoned C N A
  have hsub : slice (p*q) d R ⊆ slice (p*q) d (range N) :=
    filter_subset_filter _ (fun n hn => mem_range.mpr (hs.2.1 n (mem_sdiff.mp hn).1).2.1)
  have he (n : ℕ) (hn : n ∈ slice (p*q) d R) : (4:ℝ) = 4*flag R n := by
    simp [flag,(mem_filter.mp hn).1]
  have h₃ := (sum_congr rfl he).trans_le (sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => by unfold flag; split <;> norm_num))
  rw [sum_const,nsmul_eq_mul,mul_comm] at h₃
  exact h₃.trans (hw.trans (quota_lower hl' hll (prime hp) (prime hq)))

end
end SparseBalanced
