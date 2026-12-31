import GoldbachFreeThreshold

/-!
# A small collection of complete residue systems suffices for the target bound
-/

namespace FreeComplete
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeCoverage FreeInverse FreeThreshold PrimeFamilies FactorLoss EulerBounds
  ClassParameters PairedAsymptotic ExplicitCertificates

def window (N k : ℕ) (P : ℕ → Prop) :=
  (cutoff N).primesLE.filter fun p : ℕ => (log N)^(k+1) < p ∧ ¬p ∣ N ∧ P p

def priceK (k : ℕ) : ℝ := 72+24*k

theorem priceK_pos (k : ℕ) : 0 < priceK k := by unfold priceK; positivity

theorem cutoff_le {N : ℕ} (hn : 1 ≤ N) : cutoff N ≤ N := by
  have h := Real.log_natCast_nonneg N
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hh := Real.exp_le_exp.mpr (show log N / 512 ≤ log N by linarith)
  rw [Real.exp_log hp] at hh
  exact Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le (Real.exp_pos _).le).trans hh)

theorem light {N k : ℕ} {P : ℕ → Prop} (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hc : ((window N k P).card:ℝ) ≤ (log N)^k) : W (window N k P) ≤ 1 := by
  have hp := zero_lt_one.trans_le hl
  have h (p : ℕ) (hh : p ∈ window N k P) :
      log p / p ≤ ((log N)^k)⁻¹ := by
    obtain ⟨ht,h₁,_⟩ := mem_filter.mp hh
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp ht
    have h₀ : (0:ℝ) < p := by exact_mod_cast hpr.pos
    have h₂ := Real.log_le_log h₀ (Nat.cast_le.mpr (hle.trans (cutoff_le hn)))
    rw [← one_div,div_le_div_iff₀ h₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
      ((pow_succ' _ _).symm.trans_le h₁.le)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hc

theorem total_one {S B : Finset ℕ} {N : ℕ} (hb : good B)
    (hc : charged N 1 (row 1 (above N S) 0) ⊆ B) :
    total N 1 (above N S) ≤ E B := by
  have h : active 1 (above N S) ⊆ {0} := image_subset_iff.mpr (by simp [Nat.mod_one])
  unfold total
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    zero_le_one.trans (MaskCapacity.E_ge (fun _ hp =>
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)))).trans ?_
  rw [sum_singleton]
  exact ClassParameters.mono hb hc

theorem low_cost :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ k : ℕ, ∀ S : Finset ℕ,
      ((window N k (full S)).card:ℝ) ≤ (log N)^k → economical (priceK k) N S := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp logsum_le
  filter_upwards [ProfileSquares.asymptotics,ht.eventually (eventually_ge_atTop K)]
    with N h hK'
  intro he k S hc
  obtain ⟨hn,hl,hll,_⟩ := h
  change K ≤ log N at hK'
  let T := window N k (full S)
  let B := LogWindow.allowed N (k+1) ∪ T
  have hb : good B := (LogWindow.good_allowed _ _).union
    (fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2)
  have hs : charged N 1 (row 1 (above N S) 0) ⊆ B := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hp).2
    by_cases hd : p ∣ N
    · exact mem_union_left _ (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,Nat.ne_of_gt hn⟩))
    by_cases hle : (p:ℝ) ≤ (log N)^(k+1)
    · exact mem_union_left _ (mem_union_right _ ((PrimeBand.mem_primes
        (pow_nonneg (zero_le_one.trans hl) _)).mpr ⟨hle,hpr⟩))
    refine mem_union_right _ (mem_filter.mpr ⟨hp,not_le.mp hle,hd,?_⟩)
    rcases hh with h2|h1|hf
    · exact False.elim (hd (h2.symm ▸ even_iff_two_dvd.mp he))
    · exact False.elim (hpr.ne_one (Nat.eq_one_of_dvd_one h1))
    intro y hy
    obtain ⟨n,hn',hy'⟩ := hf y hy
    exact ⟨n,(mem_filter.mp (mem_filter.mp hn').1).1,hy'⟩
  refine ⟨1,le_rfl,one_le_pow₀ (positives hll).1,?_⟩
  rw [Nat.totient_one,Nat.cast_one,mul_one]
  refine (total_one hb hs).trans ?_
  have h₁ := split_bound hn (zero_lt_one.trans_le hl)
  rw [div_self (zero_lt_one.trans_le hl).ne'] at h₁
  have h₂ := hK _ (hK'.trans (le_self_pow₀ hl (Nat.succ_ne_zero k)))
  rw [Real.log_pow,Nat.cast_succ] at h₂
  have h₃ := LogWindow.w_union N.primeFactors (PrimeBand.primes ((log N)^(k+1)))
  have h₄ := LogWindow.w_union (LogWindow.allowed N (k+1)) T
  change W (LogWindow.allowed N (k+1)) ≤ _ at h₃
  change W B ≤ _ at h₄
  have h₅ : W T ≤ 1 := light hn hl hc
  unfold priceK
  linarith only [LogWindow.euler hb,h₁,h₂,h₃,h₄,h₅,hK _ hK',hll]

end
end FreeComplete
