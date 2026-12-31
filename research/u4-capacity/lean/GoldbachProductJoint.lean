import GoldbachProductLevels
import GoldbachProductPair

/-!
# Joint cost for several excluded classes per prime on the two surviving sides
-/

namespace ProductJoint
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidScale AvoidRows PrimeFamilies ProductWeights ProductProfile ProductPair
  PeelRows PairedAsymptotic ProductCosts ProductLimit EulerBounds
open MarkedUniform (levelZ)

def coeff (C : ℝ) := 2048 * ProductCosts.factor C
def error (C : ℝ) := allowance C + 24

theorem main_term {C : ℝ} {N k : ℕ} {B : Finset ℕ} {R : Table}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hL : 2048 * log (log N) ≤ log N)
    (hi : B ⊆ BranchTable.primes N) (hr : distinct B R k) :
    2 * ProductCosts.factor C * volume N * density (BranchTable.primes N) (blocked B R) ≤
      coeff C * CapacityUpper.sizeScale N / E B ^ k := by
  have hp : good (BranchTable.primes N) := fun _ h => BranchTable.prime h
  obtain ⟨ht,_,h₁,_⟩ := ProductLevels.size hll hL
  have h₂ := h₁.trans (EulerBounds.lower ht.le)
  have h₃ := saving hp hi hr
  have h₄ := ProductCount.density_nonneg (ok hp hr)
  have h₅ := zero_lt_one.trans_le (MaskCapacity.E_ge (hp.sub hi))
  have hL' := zero_lt_one.trans_le hl
  have h₆ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₂ (pow_pos h₅ k).le) h₄).trans h₃
  have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ coeff C * CapacityUpper.sizeScale N by
    have := zero_lt_one.trans_le hll
    unfold coeff ProductCosts.factor CapacityUpper.sizeScale
    positivity)
  rw [le_div_iff₀ (pow_pos h₅ _)]
  rw [mul_one] at h₇
  refine le_trans ?_ h₇
  unfold coeff CapacityUpper.sizeScale volume
  exact le_of_eq (by field_simp; ring)

theorem joint {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b i j : ℕ, ∀ J K : Marks, ∀ B ⊆ primes N, ∀ k : ℕ,
    10*(k:ℝ) ≤ log (log N) → ∀ R : Table, distinct B R k →
    (∀ p ∈ B, ∀ r ∈ R p, (p,r) ∈ J ∪ K) →
    (S.card:ℝ) ≤ toll C N b i j S A J K + MaskStrong.bound C b * scale N +
      coeff C * CapacityUpper.sizeScale N / E B ^ k + error C * SliceTail.err N := by
  filter_upwards [ProductPair.survivors hc,ProductGlobal.bound hc,ClassParameters.levels,
    AvoidScale.subset,ProfileSquares.asymptotics] with N hs' hg hx hi h
  intro D A hs ht S hS b i j J K B hb k hk R hr ha
  obtain ⟨T,hT,ht',hm,he⟩ := hs' D A hs ht S hS b i j J K
  have hl := h.2.1
  have hll := h.2.2.1
  have hL := h.2.2.2.1
  have h₁ := (ProductLevels.size hll hL).1
  have h₂ : 1 < levelZ N := one_lt_pow₀ h₁ (by decide)
  have h₃ := ProductLevels.cost hll hL hi hb hr hk
  have h₄ := ok (P:=BranchTable.primes N) (fun _ h => BranchTable.prime h) hr
  have h₅ (n : ℕ) (hn : n ∈ T) : avoids (BranchTable.primes N) (blocked B R) n := by
    intro p hp hh
    rcases mem_insert.mp hh with hh|hh
    · have hsub := PrimeWindow.nested (show ExplicitCertificates.cutoff N ≤ levelZ N from
        le_self_pow₀ h₁.le (by decide)) hp
      exact ht' n hn p hsub (Nat.dvd_of_mod_eq_zero hh)
    split at hh
    next hpb => exact hm n hn p (hb hpb) (ha p hpb _ hh)
    exact notMem_empty _ hh
  have h₆ := hg D A hs ht T (Or.inl (hT.trans hS)) _ h₂ hx.2.1 _ _ h₄ h₃ h₅
  have h₇ := main_term hc hl hll hL (hb.trans hi) hr
  unfold error
  linarith only [he,h₆,h₇]

end
end ProductJoint
