import GoldbachPeelLoss

/-!
# Stopping and counting the smaller of the two remaining sets
-/

namespace PeelReduction
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PeelLoop PeelLoss PairedAsymptotic

def smaller (X : State) := min X.1.card X.2.card

def leftSize (C : ℝ) (N b : ℕ) (S A : Finset ℕ) :=
  smaller (PeelFixed.limit N b (start C N S A))

def cost (C : ℝ) (b : ℕ) := MaskStrong.bound C b + 13

theorem positive {C : ℝ} (hc : 0 ≤ C) (b : ℕ) : 0 < cost C b := by
  have := PeelCore.fee_pos hc b
  unfold cost MaskStrong.bound
  positivity

theorem le (C : ℝ) (N b : ℕ) (S A : Finset ℕ) : leftSize C N b S A ≤ S.card :=
  (min_le_left _ _).trans (card_le_card (PeelFixed.greatest N b (start C N S A)).2.1)

theorem any_round {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b i : ℕ, (S.card:ℝ) ≤
      smaller (run N b i (start C N S A)) + cost C b * scale N := by
  filter_upwards [all_rounds hc] with N h
  intro D A hs ht S hS b i
  obtain ⟨h₁,h₂⟩ := h D A hs ht S hS b i
  rw [smaller,Nat.cast_min,← sub_le_iff_le_add]
  refine le_min ?_ (sub_le_iff_le_add.mpr h₂)
  unfold cost
  linarith only [h₁,MarkedUniform.scale_nonneg N]

theorem after {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b : ℕ, (S.card:ℝ) ≤ leftSize C N b S A + cost C b * scale N := by
  filter_upwards [any_round hc] with N h
  intro D A hs ht S hS b
  exact h D A hs ht S hS b ((start C N S A).1.card + (start C N S A).2.card)

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b i : ℕ, ∀ M : ℝ, (smaller (run N b i (start C N S A)):ℝ) ≤ M * scale N →
      (S.card:ℝ) ≤ (M + cost C b) * scale N := by
  filter_upwards [any_round hc] with N h
  intro D A hs ht S hS b i M hh
  rw [add_mul]
  exact (h D A hs ht S hS b i).trans (add_le_add hh le_rfl)

end
end PeelReduction
