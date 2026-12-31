import GoldbachBranchPacking

/-!
# Rich extensions away from the factors of both N and the starting modulus
-/

namespace MassWindow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeCoverage FreeInverse FreeThreshold PrimeFamilies FactorLoss EulerBounds
  ClassParameters PairedAsymptotic ExplicitCertificates FreeComplete FreeRich

def target (N m q : ℕ) : ℝ := demand N q / m.totient

def eligible (N m : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
  ¬ q ∣ m ∧ abundant (target N m) S q

def extensions (N k m : ℕ) (S : Finset ℕ) :=
  window N k (eligible N m S)

def rate (k : ℕ) : ℝ := 104+24*k

theorem cheap :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k m : ℕ, 1 ≤ m → m ≤ N → ∀ S T : Finset ℕ,
      (∀ q ∈ N.primesLE, full T q → abundant (target N m) S q) →
      ((extensions N k m S).card:ℝ) ≤ (log N)^k →
      E (charged N m T) ≤ rate k * log (log N) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp logsum_le
  filter_upwards [ProfileSquares.asymptotics,ht.eventually (eventually_ge_atTop K)]
    with N h hK'
  intro he k m hm hmn S T ht' hc
  obtain ⟨hn,hl,hll,_⟩ := h
  change K ≤ log N at hK'
  let U := extensions N k m S
  let B := (LogWindow.allowed N (k+1) ∪ U) ∪ m.primeFactors
  have hu : good U := fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hb : good B := ((LogWindow.good_allowed _ _).union hu).union (good.factors m)
  have hs : charged N m T ⊆ B := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    by_cases hdiv : p ∣ m
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr,hdiv,Nat.ne_of_gt hm⟩)
    apply mem_union_left
    by_cases hd : p ∣ N
    · exact mem_union_left _ (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,Nat.ne_of_gt hn⟩))
    by_cases hle : (p:ℝ) ≤ (log N)^(k+1)
    · exact mem_union_left _ (mem_union_right _ ((PrimeBand.mem_primes
        (pow_nonneg (zero_le_one.trans hl) _)).mpr ⟨hle,hpr⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨hp,not_le.mp hle,hd,hdiv,?_⟩)
    rcases hh with h2|h1|hf
    · exact False.elim (hd (h2.symm ▸ even_iff_two_dvd.mp he))
    · exact False.elim (hdiv h1)
    exact ht' p (PrimeWindow.nested (cutoff_le hn) hp) hf
  refine (ClassParameters.mono hb hs).trans ?_
  have hL := zero_lt_one.trans_le hl
  have h₁ := split_bound hn hL
  rw [div_self hL.ne'] at h₁
  have h₂ := hK _ (hK'.trans (le_self_pow₀ hl (Nat.succ_ne_zero k)))
  rw [Real.log_pow,Nat.cast_succ] at h₂
  have h₃ := LogWindow.w_union N.primeFactors (PrimeBand.primes ((log N)^(k+1)))
  have h₄ := LogWindow.w_union (LogWindow.allowed N (k+1)) U
  change W (LogWindow.allowed N (k+1)) ≤ _ at h₃
  have h₅ : W U ≤ 1 := light hn hl hc
  have h₆ := LogWindow.w_union (LogWindow.allowed N (k+1) ∪ U) m.primeFactors
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₇ := (div_le_one hL).mpr (Real.log_le_log hm' (Nat.cast_le.mpr hmn))
  unfold rate
  linarith only [LogWindow.euler hb,h₁,h₂,h₃,h₄,h₅,h₆,h₇,split_bound hm hL,hK _ hK',hll]

theorem trim :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k m : ℕ, 1 ≤ m → m ≤ N → ∀ S : Finset ℕ,
      ((extensions N k m S).card:ℝ) ≤ (log N)^k →
      ∃ T ⊆ S, (m.totient:ℝ)*S.card ≤ (m.totient:ℝ)*T.card + 5*scale N ∧
        E (charged N m T) ≤ rate k * log (log N) := by
  filter_upwards [cheap,FreeRich.budget] with N hc hb
  intro he k m hm hmn S hs
  have hp : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hh (q : ℕ) (hq : q ∈ N.primesLE) : 0 ≤ target N m q :=
    div_nonneg (hb.1 q hq) hp.le
  obtain ⟨T,ht,hb',ha⟩ := prune N S _ hh
  refine ⟨T,ht,?_,hc he k m hm hmn S T ha hs⟩
  unfold target at hb'
  rw [← sum_div] at hb'
  refine (mul_le_mul_of_nonneg_left hb' hp.le).trans ?_
  rw [mul_add,mul_div_cancel₀ _ hp.ne']
  exact add_le_add le_rfl hb.2

end
end MassWindow
