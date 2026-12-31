import GoldbachProductGlobal

/-!
# How repeated holes multiply the sieve saving
-/

namespace ProductProfile
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductWeights EulerBounds FactorLoss

def blocked (B : Finset ℕ) (R : Table) (p : ℕ) :=
  insert 0 (if p ∈ B then R p else ∅)

def distinct (B : Finset ℕ) (R : Table) (k : ℕ) : Prop :=
  ∀ p ∈ B, R p ⊆ range p ∧ 0 ∉ R p ∧ (R p).card = k

theorem ok {P B : Finset ℕ} {R : Table} {k : ℕ} (hp : good P) (h : distinct B R k) :
    valid P (blocked B R) := by
  refine ⟨hp,fun p hP => insert_subset (mem_range.mpr (hp p hP).pos) ?_⟩
  split
  next he => exact (h _ he).1
  exact empty_subset _

theorem count {B : Finset ℕ} {R : Table} {k : ℕ} (h : distinct B R k) (p : ℕ) :
    (blocked B R p).card = (if p ∈ B then k else 0) + 1 := by
  by_cases he : p ∈ B
  · rw [blocked,ite_eq_left he,card_insert_of_notMem (h p he).2.1,(h p he).2.2,ite_eq_left he]
  simp [blocked,he]

theorem expense {P B : Finset ℕ} {R : Table} {k : ℕ} (hi : B ⊆ P) (h : distinct B R k) :
    load P (blocked B R) = W P + k * W B := by
  have he : P.filter (fun p => p ∈ B) = B := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hp => ⟨hi hp,hp⟩⟩
  have hx (p : ℕ) (_ : p ∈ P) :
      log p * freq (blocked B R) p = log p / p + if p ∈ B then k * (log p / p) else 0 := by
    rw [freq,count h]
    split <;> push_cast <;> ring
  rw [load,sum_congr rfl hx,sum_add_distrib,← sum_filter,he,← mul_sum]
  rfl

theorem bernoulli {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (1 - ((k:ℝ)+1)/p) * (factor p * factor p ^ k) ≤ 1 := by
  have h₀ : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h₁ : 0 < (p:ℝ) := by linarith
  have h₂ : 1/(p:ℝ) ≤ 1 := (div_le_one h₁).mpr h₀.le
  have h₃ := one_add_mul_le_pow (show (-2:ℝ) ≤ -(1/(p:ℝ)) by linarith) (k+1)
  have h₄ : 1 - ((k:ℝ)+1)/p ≤ (1 - 1/(p:ℝ))^(k+1) := by
    rw [sub_eq_add_neg 1 (1/(p:ℝ))]
    push_cast at h₃
    exact le_trans (le_of_eq (by ring)) h₃
  have h₅ : 0 ≤ factor p := zero_le_one.trans (factor_ge hp)
  refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_eq ?_
  have he : (1 - 1/(p:ℝ)) * factor p = 1 := by rw [factor]; field_simp
  rw [← pow_succ',← mul_pow,he,one_pow]

theorem saving {P B : Finset ℕ} {R : Table} {k : ℕ}
    (hp : good P) (hi : B ⊆ P) (h : distinct B R k) :
    density P (blocked B R) * (E P * E B ^ k) ≤ 1 := by
  have he : E B ^ k = ∏ p ∈ P, if p ∈ B then factor p ^ k else 1 := by
    rw [prod_ite_mem,inter_eq_right.mpr hi,E,prod_pow]
  rw [he,density,E,← prod_mul_distrib,← prod_mul_distrib]
  have hv := ok hp h
  refine le_trans ?_ (show (∏ _p ∈ P, (1:ℝ)) ≤ 1 by simp)
  refine prod_le_prod₀ (fun p hP => ?_) fun p hP => ?_
  · have h₀ := sub_nonneg.mpr (rate (hp p hP).pos (hv.2 _ hP)).2
    have h₁ : 0 ≤ factor p := zero_le_one.trans (factor_ge (hp p hP))
    split <;> positivity
  rw [freq,count h]
  by_cases hh : p ∈ B
  · simpa [hh] using bernoulli (hp p hP) k
  simpa [hh] using bernoulli (hp p hP) 0

end
end ProductProfile
