import GoldbachRareShared
import GoldbachRareCount

/-!
# A common sparse set includes all targets with few surviving pairs
-/

namespace RareNearby
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareSurvivors RareShared RareMean

def collective (C : ℝ) (N : ℕ) :=
  (Icc 1 N).filter fun y => ∃ D A : Finset ℕ, Shape N D A ∧ Tests C N D A ∧ y ∈ holes N D

theorem union_bound {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, collective C N ⊆ targets N ∧
      ((collective C N).card:ℝ) ≤ N/(log N)^k := by
  filter_upwards [shared hc,RareSparse.all_exponents k] with N h hh
  have hi : collective C N ⊆ targets N := by
    intro y hy
    obtain ⟨_,D,A,hs,ht,hf⟩ := mem_filter.mp hy
    exact h D A hs ht hf
  exact ⟨hi,(Nat.cast_le.mpr (card_le_card hi)).trans hh⟩

theorem nearby {C : ℝ} (hc : 0 ≤ C) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      N ∈ holes N D ∧ holes N D ⊆ targets N ∧ ((holes N D).card:ℝ) ≤ N/(log N)^k := by
  filter_upwards [shared hc,RareSparse.all_exponents k,eventually_ge_atTop 1]
    with N h hu hn
  intro he D A hs ht
  have hi := h D A hs ht
  refine ⟨?_,hi,(Nat.cast_le.mpr (card_le_card hi)).trans hu⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩,he,by omega,?_⟩
  simp only [rich,center hs,card_empty,Nat.cast_zero,zero_mul,not_lt]
  positivity

end
end RareNearby
