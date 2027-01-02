import GoldbachQuotaTriangle

/-!
# An explicit stronger table allowance with a movable cutoff
-/

namespace QuotaWindow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanLoad FanRows FanPrime FanGlobal PrimeWindow QuotaTriangle

def cutoff (C : ℝ) (N : ℕ) := low (C+1) N
def stripe (C : ℝ) (N : ℕ) := band (cutoff C N) (2*cutoff C N)
def tailSet (C : ℝ) (N : ℕ) := band (2*cutoff C N) (sqrt N)
def slots (N : ℕ) (P : Finset ℕ) := ∑ p ∈ P, FanLoad.room N p
def old (C : ℝ) (N : ℕ) :=
  ((primes (cutoff C N)).card:ℝ)*(tolerance C N+1) + slots N (window (C+1) N)
def revised (C : ℝ) (N : ℕ) :=
  ((primes (2*cutoff C N)).card:ℝ)*(tolerance C N+1) + slots N (tailSet C N)
    - triangle (tailSet C N)

variable {C : ℝ} {N : ℕ}

theorem nested {a b : ℝ} (h : a ≤ b) : primes a ⊆ primes b :=
  PrimeWindow.nested (Nat.floor_mono h)

theorem widening (hc : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, 2*cutoff C N ≤ sqrt N := by
  filter_upwards [ProfileSquares.asymptotics, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2)] with N hn hl
  change 2 ≤ log N at hl
  have hp := zero_lt_one.trans_le hn.2.1
  rw [cutoff,(basic hn.2.1).1,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  rw [rpow_add_one hp.ne']
  exact mul_le_mul_of_nonneg_left (hl.trans (le_mul_of_one_le_left hp.le (one_le_rpow hn.2.1 hc))) (sqrt_nonneg _)

theorem split (hy : 0 ≤ cutoff C N) (hl : 2*cutoff C N ≤ sqrt N) :
    old C N - revised C N = triangle (tailSet C N) + slots N (stripe C N)
      - (stripe C N).card * (tolerance C N + 1) := by
  have he : primes (cutoff C N) ⊆ primes (2*cutoff C N) := nested (by linarith)
  have hf := nested hl
  have h₁ : ((primes (2*cutoff C N)).card:ℝ) =
      (stripe C N).card + ((primes (cutoff C N)).card:ℝ) := by
    unfold stripe band
    exact_mod_cast (card_sdiff_add_card_eq_card he).symm
  have h₂ : slots N (window (C+1) N) = slots N (stripe C N) + slots N (tailSet C N) := by
    have hw {S T : Finset ℕ} (hs : S ⊆ T) : slots N (T \ S) = slots N T - slots N S :=
      eq_sub_iff_add_eq.mpr (sum_sdiff hs)
    change slots N (primes (sqrt N) \ primes (cutoff C N)) =
      slots N (primes (2*cutoff C N) \ primes (cutoff C N)) +
      slots N (primes (sqrt N) \ primes (2*cutoff C N))
    rw [hw (he.trans hf),hw he,hw hf]
    ring
  unfold old revised
  rw [h₁,h₂]
  ring

theorem upper {D A U : Finset ℕ} (hr : Ready (C+1) N)
    (hl : 2*cutoff C N ≤ sqrt N) (hs : Shape N D A) (ht : Pass C N D A) (hu : U ⊆ A) :
    (U.card:ℝ) ≤ revised C N := by
  have hy : 0 ≤ cutoff C N := hr.1
  have he : tailSet C N ⊆ window (C+1) N :=
    sdiff_subset_sdiff (Subset.refl _) (nested (show cutoff C N ≤ 2*cutoff C N by linarith))
  have hm := sum_le_sum (s:=tailSet C N) fun _ hp => deduct hs hu hr he hp
  rw [sum_add_distrib] at hm
  have h₀ : (∑ p ∈ primes (2*cutoff C N), load U p) ≤
      ((primes (2*cutoff C N)).card:ℝ) * (tolerance C N+1) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hb,hp'⟩ := (mem_primes (show 0 ≤ 2*cutoff C N by positivity)).mp hp
    exact FanLoad.small hs ht hu hp' (hb.trans hl)
  have h : (U.card:ℝ) =
      (∑ p ∈ primes (2*cutoff C N), load U p) + ∑ p ∈ tailSet C N, load U p := by
    rw [tailSet,band,add_comm,sum_sdiff (nested hl),part]
    rw [filter_true_of_mem (QuotaRows.index hs hu)]
  change (∑ p ∈ tailSet C N, load U p) + triangle (tailSet C N) ≤ slots N (tailSet C N) at hm
  unfold revised
  linarith only [h,h₀,hm]

end
end QuotaWindow
