import GoldbachDeficitDensity

/-!
# An arbitrary table of missing classes on one progression
-/

namespace DeficitRow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows DeficitMass DeficitDensity ProductProfile ProductCosts ProductLimit
  ProductJoint ProductException ClassParameters DivisorMoments PrimeFamilies EulerBounds
open MarkedUniform (levelZ)

def permitted (N m : ℕ) : Prop := 1 ≤ m ∧ m ≤ level N ^ 2 ∧ tau m ≤ (log N)^22

def price (C : ℝ) (N m : ℕ) := coeff C * CapacityUpper.sizeScale N / m.totient
def loss (C : ℝ) (N m : ℕ) := allowance C * SliceTail.err N / m

theorem simplify {C : ℝ} {N m : ℕ} {B : Finset ℕ} {R : Table} (hc : 0 ≤ C)
    (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) (hL : 2048 * log (log N) ≤ log N)
    (hm : 1 ≤ m) (hi : B ⊆ usable N m) (h : DeficitMass.valid B R) :
    2 * ProductCosts.factor C * volume N * density (usable N m) (blocked B R) / m ≤
      price C N m * remaining B R := by
  have hg : good (usable N m) := ClassLift.good_others _ _
  have h₀ := ProductCount.density_nonneg (DeficitMass.ok hg h)
  have h₁ := mul_le_mul_of_nonneg_left (base hm hll hL) h₀
  rw [← mul_assoc _ (E _) _,exact_density hg hi h] at h₁
  have hp := zero_lt_one.trans_le hl
  have h₂ : 0 ≤ coeff C * CapacityUpper.sizeScale N := by
    have := zero_lt_one.trans_le hll
    unfold coeff ProductCosts.factor CapacityUpper.sizeScale
    positivity
  have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ h₂)
    (Nat.cast_nonneg (α:=ℝ) m)
  rw [mul_div_assoc _ (remaining B R * P m) _, mul_div_assoc _ (P m) _,totient hm] at h₃
  refine le_trans ?_ (h₃.trans_eq ?_)
  · unfold coeff volume CapacityUpper.sizeScale
    exact le_of_eq (by field_simp; ring)
  · unfold price
    ring

theorem row_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → FreeCoverage.rough (levelZ N) U →
    ∀ d < N, d ∉ exceptional C N A → ∀ m, permitted N m → ProductCount.row m d U →
    ∀ B ⊆ usable N m, ∀ R : Table, DeficitMass.valid B R →
      charge B R ≤ 5 * log (ExplicitCertificates.cutoff N) → (∀ n ∈ U, avoids B R n) →
      (U.card:ℝ) ≤ price C N m * remaining B R + loss C N m := by
  filter_upwards [ProductLimit.without_mass hc,levels,ProfileSquares.asymptotics]
    with N hh hv h
  intro D A hs ht U hU hu d hd hgood m hm hr B hi R hR hw ha
  obtain ⟨hm,hx,hτ⟩ := hm
  have hl := h.2.1
  have hll := h.2.2.1
  have hL := h.2.2.2.1
  have hz := (ProductLevels.size hll hL).1
  have h₁ : 1 < levelZ N := one_lt_pow₀ hz (by decide)
  have hg : good (usable N m) := ClassLift.good_others _ _
  have h₂ (n : ℕ) (hn : n ∈ U) : avoids (usable N m) (blocked B R) n := by
    intro p hp he
    rcases mem_insert.mp he with he|he
    · have hs' := PrimeWindow.nested (show ExplicitCertificates.cutoff N ≤ levelZ N from
        le_self_pow₀ hz.le (by decide)) (mem_filter.mp hp).1
      exact hu n hn p hs' (Nat.dvd_of_mod_eq_zero he)
    split at he
    next hpb => exact ha n hn p hpb he
    exact notMem_empty _ he
  have h₃ := hh D A hs ht U hU d hd hgood m hm hx hτ hr _ h₁ hv.2.1 _ _
    (DeficitMass.ok hg hR) (ClassLift.coprime _ _) (level_cost hll hL hi hR hw) h₂
  rw [add_div] at h₃
  exact h₃.trans (add_le_add (simplify hc hl hll hL hm hi hR) le_rfl)

end
end DeficitRow
