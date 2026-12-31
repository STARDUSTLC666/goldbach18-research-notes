import GoldbachBranchTable

/-!
# A bounded list of exceptions in each branch costs only a constant factor
-/

namespace BranchPrice
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeCoverage FreeThreshold RowUniform PrimeFamilies
  EulerBounds BranchTable PairedAsymptotic
open MarkedUniform (levelZ)

theorem harmonic :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ primes N, ((p:ℝ)-1)⁻¹) ≤ 2*log (log N) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [PrimeCount.harmonic,eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop (log 32+1))]
    with N hh hn h
  change log 32+1 ≤ log (log N) at h
  have hi : primes N ⊆ N.primesLE := PrimeWindow.nested (FreeComplete.cutoff_le hn)
  have hp (p : ℕ) (hp : p ∈ N.primesLE) (_ : p ∉ primes N) : 0 ≤ ((p:ℝ)-1)⁻¹ := by
    have : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    positivity
  refine (sum_le_sum_of_subset_of_nonneg hi hp).trans (hh.trans ?_)
  unfold PrimeCount.ell
  linarith

theorem bounded {B : Finset ℕ} (hb : good B) {k : ℕ} (hk : B.card ≤ k) : E B ≤ 2^k := by
  have h (p : ℕ) (hp : p ∈ B) : EulerBounds.factor p ≤ 2 := by
    have ht : (2:ℝ) ≤ p := by exact_mod_cast (hb p hp).two_le
    rw [EulerBounds.factor,div_le_iff₀ (by linarith)]
    linarith
  refine (prod_le_prod₀ (fun p hp => zero_le_one.trans (factor_ge (hb p hp))) h).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (by norm_num) hk

theorem price_sum {N : ℕ} (hh : (∑ p ∈ primes N, ((p:ℝ)-1)⁻¹) ≤ 2*log (log N))
    (B : ℕ → Finset ℕ) {J : ℝ} (hj : 0 ≤ J) (hb : ∀ p ∈ primes N, E (B p) ≤ J) :
    (∑ p ∈ primes N, E (B p) / p.totient) ≤ 2*J*log (log N) := by
  have h (p : ℕ) (hp : p ∈ primes N) : E (B p) / p.totient ≤ J * ((p:ℝ)-1)⁻¹ := by
    have ht := prime hp
    refine (div_le_div_of_nonneg_right (hb p hp) (Nat.cast_nonneg _)).trans_eq ?_
    rw [Nat.totient_prime ht,Nat.cast_sub ht.pos,Nat.cast_one,div_eq_mul_inv]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hh hj).trans_eq (by ring)

theorem branches {N b : ℕ} (a : Table) (h : ∀ m ∈ keys N, (a.skip m).card ≤ b)
    (m : ℕ) (hm : m ∈ keys N) : E (blocked N a m) ≤ 2^(b+2) := by
  have hs : blocked N a m ⊆ insert m (insert 2 (a.skip m)) := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    by_contra hn
    simp only [mem_insert,not_or] at hn
    refine hh ⟨hp,hn.2.1,?_,hn.2.2⟩
    intro hd
    rcases mem_insert.mp hm with h'|h'
    · rw [h'] at hd
      exact (prime hp).ne_one (Nat.eq_one_of_dvd_one hd)
    exact hn.1 ((Nat.prime_dvd_prime_iff_eq (prime hp) (prime h')).mp hd)
  refine bounded (fun _ hp => prime (mem_filter.mp hp).1) ?_
  change (blocked N a m).card ≤ b+2
  have h₁ := (card_le_card hs).trans (card_insert_le _ _)
  have h₂ := card_insert_le 2 (a.skip m)
  have h₃ := h m hm
  omega

theorem budget_bound :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, ∀ a : Table, (∀ m ∈ keys N, (a.skip m).card ≤ b) →
      budget N a ≤ (3*2^(b+2))*log (log N) := by
  filter_upwards [harmonic,ProfileSquares.asymptotics] with N hh h
  intro b a ha
  have ht := branches a ha
  have hn : 1 ∉ primes N := fun h' => (prime h').ne_one rfl
  have hw := price_sum hh (blocked N a) (by positivity : (0:ℝ) ≤ 2^(b+2))
    (fun p hp => ht p (mem_insert_of_mem hp))
  have hs := ht 1 (mem_insert_self _ _)
  unfold budget keys
  rw [sum_insert hn,Nat.totient_one,Nat.cast_one,div_one]
  have h₁ := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2^(b+2)) h.2.2.1
  linarith only [hw,hs,h₁]

theorem enough {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → rough (levelZ N) S → ∀ a : Table, valid N a →
    ∀ b : ℕ, (∀ m ∈ keys N, (a.skip m).card ≤ b) →
      ((S.filter (fun n => ¬ready N a n)).card:ℝ) ≤
        (FreeMain.coeff C * (3*2^(b+2)) + 400) * scale N := by
  filter_upwards [budget_bound,priced hc] with N h hw
  intro D A hs ht S hS hr a ha b hb
  have h₁ := (card_le_card (fails (N:=N) (S:=S) a)).trans card_biUnion_le
  refine le_trans ?_ (hw D A hs ht S hS hr a ha _ (h b a hb))
  exact_mod_cast h₁

end
end BranchPrice
