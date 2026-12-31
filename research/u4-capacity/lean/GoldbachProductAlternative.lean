import GoldbachProductCommon

/-!
# The necessary residue profile for every large subset of a residual family
-/

namespace ProductAlternative
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductPersist ProductThreshold PeelLoss PairedAsymptotic EulerBounds

def widespread (C : ℝ) (N g : ℕ) (Y A : Finset ℕ) : Prop :=
  ∀ S ⊆ Y, Y.card ≤ 2*S.card → ∀ k : ℕ, 1 ≤ k → 10*(k:ℝ) ≤ log (log N) →
    let B := throughout N g k (start C N S A)
    log (log N) * E (AvoidScale.primes N) ^ k < log N * E B ^ k ∧
      (log N / log (log N))^(k-1) < (2048*(1 + log ((B.card:ℝ)+1)))^k

theorem alternative {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ Y ⊆ D, ∀ g : ℕ, (PeelReduction.leftSize C N g Y A:ℝ) ≤
      2 * constant C g * scale N ∨ widespread C N g Y A := by
  filter_upwards [many hc] with N h
  intro D A hs ht Y hY g
  refine or_iff_not_imp_left.mpr ?_
  intro hh S hS hcard
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (PeelReduction.le C N g Y A)
  have he : (Y.card:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast hcard
  exact h D A hs ht S (hS.trans hY) g (by linarith only [hh,hi,he])

end
end ProductAlternative
