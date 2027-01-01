import GoldbachFanLoad

/-!
# Uniform savings for any smaller logarithmic cutoff
-/

namespace FanTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad

theorem budget {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      ((primes (low (C+1+k) N)).card:ℝ) * (tolerance C N+1) * log N ^ k ≤ 12*J N := by
  let a := C+1+(k:ℝ)
  filter_upwards [ProfileSquares.asymptotics,(grows a).eventually pi_bounds,
    CapacityUpper.lower_wide (a-4)] with N hn hp ht
  have hl := hn.2.1
  have hd := zero_lt_one.trans_le hl
  have hq : 1 ≤ sqrt N := one_le_sqrt.mpr (by exact_mod_cast hn.1)
  have htol : 1 ≤ tolerance C N := one_le_mul_of_one_le_of_one_le hq (one_le_rpow hl hc)
  have hg : 0 ≤ low a N := by rw [(basic hl).1];positivity
  change log N/3 ≤ log (low a N) at ht
  have hπ : ((primes (low a N)).card:ℝ) ≤ 6*low a N/log N := by
    refine hp.2.trans ?_
    rw [div_le_div_iff₀ (by linarith) hd]
    linarith only [mul_le_mul_of_nonneg_left ht hg]
  have h := mul_le_mul hπ (by linarith : tolerance C N+1 ≤ 2*tolerance C N)
    (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ log N ^ k)).trans_eq ?_
  rw [(basic hl).1]
  unfold a J tolerance
  rw [Real.rpow_add_natCast hd.ne',rpow_add_one hd.ne']
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]

theorem small_sum {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
      ∀ U ⊆ A, (∑ p ∈ primes (low (C+1+k) N), load U p)*log N^k ≤ 12*J N := by
  filter_upwards [budget hc k,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht U hu
  have he := hn.2.1
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hl : 0 ≤ low (C+1+k) N := by rw [(basic he).1];positivity
  obtain ⟨h₁,h₂⟩ := (mem_primes hl).mp hp
  exact small hs ht hu h₂ (h₁.trans (cut (by positivity) he).1)

end
end FanTail
