import GoldbachBranchPrice

/-!
# Quantitative second-level residues and witnesses to failed branches
-/

namespace BranchPrune
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BranchTable BranchPrice FreeCoverage FreeRich EulerBounds MaskCapacity RowUniform
  PrimeFamilies PairedAsymptotic
open MarkedUniform (levelZ)

def quota (N p q : ℕ) : ℝ :=
  base N / log (log N) * ((p:ℝ)-1)⁻¹ * ((q:ℝ)-1)⁻¹

def nextPrimes (N : ℕ) (S : Finset ℕ) (p y : ℕ) :=
  (primes N).filter fun q => q ≠ p ∧ q ≠ 2 ∧ abundant (quota N p) (population S p y) q

def branches (N b : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ y : ℕ, ¬p ∣ y → b < (nextPrimes N S p y).card

def fee (N p : ℕ) := 2*base N*((p:ℝ)-1)⁻¹

theorem quota_bound :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ primes N, (∀ q ∈ N.primesLE, 0 ≤ quota N p q) ∧
      (∑ q ∈ N.primesLE, quota N p q) ≤ fee N p := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [PrimeCount.harmonic,ProfileSquares.asymptotics,
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop (log 32+1))]
    with N hh hn h
  intro p hp
  change log 32+1 ≤ log (log N) at h
  have h₁ := base_nonneg hn.2.1
  have h₂ := zero_lt_one.trans_le hn.2.2.1
  have h₃ : 1 < (p:ℝ) := by exact_mod_cast (prime hp).one_lt
  constructor
  · intro q hq
    have : 1 < (q:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.one_lt
    unfold quota
    positivity
  · have h₄ := hh.trans (show PrimeCount.ell N + (log 32 + 1) ≤ 2*log (log N) by
      unfold PrimeCount.ell; linarith only [h])
    unfold quota fee
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq ?_
    field_simp

theorem fee_total :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ primes N, fee N p) ≤ 4*scale N := by
  filter_upwards [BranchPrice.harmonic,ProfileSquares.asymptotics] with N h hn
  have hb := base_nonneg hn.2.1
  unfold fee
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [← base_scale]
  ring

theorem charge_limit {N b p y : ℕ} {T S : Finset ℕ}
    (hn : 1 ≤ N) (hh : (nextPrimes N S p y).card ≤ b)
    (ht : ∀ q ∈ N.primesLE, full T q → abundant (quota N p) (population S p y) q)
    (hp : p ∈ primes N) :
    E (charged N p T) ≤ 2^(b+2) := by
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
  refine bounded hg ?_
  have h₁ := (card_le_card hu).trans (card_insert_le _ _)
  have h₂ := card_insert_le p (nextPrimes N S p y)
  omega

def witness (N b : ℕ) (S : Finset ℕ) (p : ℕ) (V T : Finset ℕ) : Prop :=
  (∃ r ∈ range p, T ⊆ row p S r) ∧ E (charged N p T) ≤ 2^(b+2) ∧
  (V.card:ℝ) ≤ T.card + fee N p ∧
  (¬branches N b S p → ¬full (S \ V) p)

theorem choose_row :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, ∀ S : Finset ℕ, ∀ p ∈ primes N,
      ∃ V T, witness N b S p V T := by
  filter_upwards [quota_bound,ProfileSquares.asymptotics] with N hw h
  intro b S p hp
  have hpr := prime hp
  obtain ⟨h₀,h₁⟩ := hw p hp
  by_cases hh : branches N b S p
  · have hz : E (charged N p ∅) ≤ 2^(b+2) := by
      have hsub : charged N p ∅ ⊆ {2,p} := by
        intro q hq
        obtain ⟨hq,hpay⟩ := mem_filter.mp hq
        have hq' := prime (N:=N) hq
        rcases hpay with h₂|hd|hf
        · exact mem_insert.mpr (Or.inl h₂)
        · exact mem_insert_of_mem (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq' hpr).mp hd))
        obtain ⟨_,hn,_⟩ := hf 1 (by simpa using hq'.ne_one)
        simp at hn
      have hg : good (charged N p ∅) := fun _ h => prime (N:=N) (mem_filter.mp h).1
      apply bounded hg
      have hi := (card_le_card hsub).trans (card_insert_le _ _)
      rw [card_singleton] at hi
      omega
    have hf : 0 ≤ fee N p := (sum_nonneg h₀).trans h₁
    exact ⟨∅,∅,⟨0,mem_range.mpr hpr.pos,empty_subset _⟩,hz,
      le_add_of_nonneg_right hf,fun h' => False.elim (h' hh)⟩
  unfold branches at hh
  push Not at hh
  obtain ⟨y,hy,hb⟩ := hh
  obtain ⟨T,hT,hc,hg⟩ := prune N (population S p y) (quota N p) h₀
  refine ⟨population S p y,T,⟨y % p,mem_range.mpr (Nat.mod_lt y hpr.pos),hT⟩,
    charge_limit h.1 hb hg hp,hc.trans (add_le_add le_rfl h₁),?_⟩
  intro _ hf
  obtain ⟨n,hn,he⟩ := hf y hy
  exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1,he⟩)

end
end BranchPrune
