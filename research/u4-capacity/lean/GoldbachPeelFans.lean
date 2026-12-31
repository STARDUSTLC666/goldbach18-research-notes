import GoldbachPeelBranch

/-!
# A choice of second primes through every point and every initial prime
-/

namespace PeelFans
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BranchTable BranchPrune FreeCoverage FreeRich FreeMain MaskCapacity
  EulerBounds PeelUniform PeelBranch PairedAsymptotic
open MarkedUniform (levelZ)

def many (N b : ℕ) (U : Finset ℕ) : Prop :=
  ∀ p ∈ AvoidScale.primes N, ∀ n ∈ U, b < (nextPrimes N U p n).card

def distant (N k : ℕ) (U : Finset ℕ) : Prop :=
  ∀ p ∈ AvoidScale.primes N, ∀ n ∈ U,
    (log N)^k < ((MassWindow.extensions N k p (row p U (n % p))).card:ℝ) ∧
      MassWindow.extensions N k p (row p U (n % p)) ⊆ nextPrimes N U p n

def expense (C : ℝ) (k : ℕ) := 2*(coeff C * MassWindow.rate k + 15)

theorem pos {C : ℝ} (hc : 0 ≤ C) (k : ℕ) : 0 < expense C k := by
  have := coeff_pos hc
  unfold expense MassWindow.rate
  positivity

theorem near {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, controlled C N S → rough (levelZ N) S →
    ∀ b : ℕ, PeelStable.stable N (widthCost C b * base N) S → many N b S := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [AvoidScale.subset,quota_bound,ClassParameters.levels,
    ProfileSquares.asymptotics,hg.eventually (eventually_ge_atTop 2)] with N hsub hq hv h hl
  intro S hu hs b hb p hp n hn
  have hp' := hsub hp
  have hpr := prime hp'
  have hh := (div_lt_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hpr.pos)).mp (hb p hp n hn)
  by_contra! hno
  obtain ⟨ha,hf⟩ := hq p hp'
  obtain ⟨T,hT,hcard,ht⟩ := prune N (population S p n) (quota N p) ha
  have he := PeelBranch.charge_limit h.1 hno ht hp'
  rw [as_row] at hT hcard
  have h₁ := prime_row hv.1 hv.2.1 hl hu hs hp' hT
  have h₂ := mul_le_mul_of_nonneg_left he
    (mul_nonneg (coeff_pos hc).le (base_nonneg h.2.1))
  have h₃ := mul_le_mul_of_nonneg_left (hcard.trans (add_le_add le_rfl hf))
    (Nat.cast_nonneg (α:=ℝ) p.totient)
  have h₄ : (p.totient:ℝ) * fee N p = 2 * base N := by
    have h₀ : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
    rw [fee,Nat.totient_prime hpr,Nat.cast_sub hpr.pos,Nat.cast_one]
    field_simp
  have h₅ := mul_le_mul_of_nonneg_right (twice hpr)
    (Nat.cast_nonneg (α:=ℝ) (row p S (n % p)).card)
  unfold widthCost at hh
  linarith only [hh,h₁,h₂,h₃,h₄,h₅,tiny h.2.1 h.2.2.1]

theorem far {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N →
    ∀ S : Finset ℕ, controlled C N S → rough (levelZ N) S →
    ∀ k : ℕ, PeelStable.stable N (expense C k * scale N) S → distant N k S := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [AvoidScale.subset,MassWindow.trim,ClassParameters.levels,
    ProfileSquares.asymptotics,hg.eventually (eventually_ge_atTop 2)] with N hsub hq hv h hl
  intro he S hu hs k hb p hp n hn
  have hp' := hsub hp
  have hpr := prime hp'
  have hh := (div_lt_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hpr.pos)).mp (hb p hp n hn)
  refine ⟨?_,MassCells.extend he h.2.1 h.2.2.1 hp'⟩
  by_contra! hno
  have hpn := (Nat.mem_primesLE.mp hp').1.trans (FreeComplete.cutoff_le h.1)
  obtain ⟨T,hT,hcard,ht⟩ := hq he k p hpr.pos hpn (row p S (n % p)) hno
  have h₁ := prime_row hv.1 hv.2.1 hl hu hs hp' hT
  have h₂ := mul_le_mul_of_nonneg_left ht
    (mul_nonneg (coeff_pos hc).le (base_nonneg h.2.1))
  have h₃ := mul_le_mul_of_nonneg_right (twice hpr)
    (Nat.cast_nonneg (α:=ℝ) (row p S (n % p)).card)
  have h₄ : coeff C * base N * (MassWindow.rate k * log (log N)) =
      coeff C * MassWindow.rate k * scale N := by rw [← base_scale]; ring
  rw [h₄] at h₂
  unfold expense at hh
  linarith only [hh,h₁,h₂,h₃,hcard,SliceTail.err_le h.2.1 h.2.2.1]

end
end PeelFans
