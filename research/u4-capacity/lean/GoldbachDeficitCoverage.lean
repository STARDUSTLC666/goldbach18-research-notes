import GoldbachDeficitFrequency

/-!
# Explicit prime fractions and common nonzero classes for both columns at every round
-/

namespace DeficitCoverage
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitLower DeficitPair DeficitAlternative DeficitMean DeficitFrequency
  PeelLoop PeelLoss PairedAsymptotic
open ProductScarce (size)

def extensive (N b z₀ : ℕ) (X : State) : Prop :=
  let Z := PeelFixed.limit N b X
  let R := missing Z.1 Z.2
  (∀ z : ℕ, z₀ ≤ z → z ≤ top N →
      let s := ∑ p ∈ z.primesLE, ((R p).card:ℝ)
      s < 16 * log (log N) * log z * z.primesLE.card ∧
      64 * s < log N * z.primesLE.card ∧
      256 * (many N z Z.1 Z.2).card < z.primesLE.card) ∧
  ∀ p ∈ (top N).primesLE, R p ⊆ range p ∧ 0 ∉ R p ∧
    ∀ r < p, r ≠ 0 → r ∉ R p → ∀ i j : ℕ,
      (Z.1.card:ℝ) < 4*((p:ℝ)-1) * size (run N b i X).1 (p,r) ∧
      (Z.2.card:ℝ) < 4*((p:ℝ)-1) * size (run N b j X).2 (p,r)

theorem strong_prefixes :
    ∃ z₀ : ℕ, 1 ≤ z₀ ∧ ∀ᶠ N : ℕ in atTop, z₀ ≤ top N ∧
      ∀ b X, strong N b X → extensive N b z₀ X := by
  obtain ⟨z₀,h₀,h⟩ := all_prefixes
  refine ⟨z₀,h₀,?_⟩
  filter_upwards [h] with N hh
  refine ⟨hh.1,?_⟩
  intro b X hx
  unfold extensive
  intro Z R
  have hZ : resistant N Z.1 ∧ resistant N Z.2 := hx.1 (X.1.card + X.2.card)
  refine ⟨hh.2 Z.1 Z.2 hZ.1.2 hZ.2.2,?_⟩
  intro p hp
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hl := valid_thin Z.1 {p} p (mem_singleton_self _)
  have hr := valid_thin Z.2 {p} p (mem_singleton_self _)
  refine ⟨union_subset hl.1 hr.1,fun e => (mem_union.mp e).elim hl.2 hr.2,?_⟩
  intro r h₁ h₂ he i j
  obtain ⟨hc,h₃,h₄,_⟩ := PeelFixed.greatest N b X
  have hi := persists (N:=N) h₃ h₄ hc
  exact ⟨larger (hi i).1 hpr h₁ h₂ (fun e => he (mem_union_left _ e)),
    larger (hi j).2 hpr h₁ h₂ (fun e => he (mem_union_right _ e))⟩

theorem coverage {C : ℝ} (hc : 0 ≤ C) :
    ∃ z₀ : ℕ, 1 ≤ z₀ ∧ ∀ᶠ N : ℕ in atTop, z₀ ≤ top N ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → ∀ S ⊆ D, ∀ b,
        bound C b * scale N < S.card → extensive N b z₀ (start C N S A) := by
  obtain ⟨z₀,h₀,h⟩ := strong_prefixes
  refine ⟨z₀,h₀,?_⟩
  filter_upwards [h,rounds hc] with N hh hr
  exact ⟨hh.1,fun D A hs ht S hS b hcard => hh.2 b _ (hr D A hs ht S hS b hcard)⟩

end
end DeficitCoverage
