import GoldbachBalancePair

/-!
# One simultaneous condition for every half-sized subfamily in the residual problem
-/

namespace BalanceAlternative
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalancePair BalanceOriginal PeelLoop PeelLoss PairedAsymptotic

def strong (N b : ℕ) (X : State) : Prop :=
  (∀ i, regular N (run N b i X).1 ∧ regular N (run N b i X).2) ∧ shared N b X

def widespread (C : ℝ) (N b : ℕ) (Y A : Finset ℕ) : Prop :=
  ∀ S ⊆ Y, Y.card ≤ 2*S.card → strong N b (start C N S A)

def bound (C : ℝ) (b : ℕ) := PeelReduction.cost C b + (constant C + 1)

theorem positive {C : ℝ} (hc : 0 ≤ C) (b : ℕ) : 0 < bound C b := by
  unfold bound
  linarith only [PeelReduction.positive hc b,BalanceOriginal.positive hc]

theorem necessary {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
    (constant C + 1) * scale N < U.card → regular N U := by
  filter_upwards [BalanceOriginal.global hc] with N hh
  intro D A hs ht U hU hu
  have hf := MarkedUniform.scale_nonneg N
  have h₁ := mul_nonneg (BalanceOriginal.positive hc).le hf
  have hi : U ⊆ range N := fun n hn => mem_range.mpr (hU.elim
    (fun h => (hs.1 n (h hn)).2) (fun h => (hs.2.1 n (h hn)).2.1))
  exact ⟨by linarith only [h₁,hu],(card_le_card hi).trans_eq (card_range _),
    hh D A hs ht _ hU (by linarith only [hf,hu])⟩

theorem rounds {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b, bound C b * scale N < S.card → strong N b (start C N S A) := by
  filter_upwards [necessary hc,PeelReduction.any_round hc,BalanceLevels.eventually_ready] with N hh hr hv
  intro D A hs ht S hS b hb
  let X := start C N S A
  have h (i : ℕ) : regular N (run N b i X).1 ∧ regular N (run N b i X).2 := by
    have h₀ := hr D A hs ht S hS b i
    have h₁ := PeelFixed.sub N b i X
    have h₂ : (constant C + 1) * scale N < (PeelReduction.smaller (run N b i X):ℝ) := by
      unfold bound at hb
      unfold X
      linarith only [hb,h₀]
    rw [PeelReduction.smaller,Nat.cast_min,lt_min_iff] at h₂
    exact ⟨hh D A hs ht _ (Or.inl (h₁.1.trans hS)) h₂.1,
      hh D A hs ht _ (Or.inr (h₁.2.trans (filter_subset _ _))) h₂.2⟩
  exact ⟨h,BalancePair.simultaneous hv h⟩

theorem alternative {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ Y ⊆ D, ∀ b : ℕ, (PeelReduction.leftSize C N b Y A:ℝ) ≤
      2 * bound C b * scale N ∨ widespread C N b Y A := by
  filter_upwards [rounds hc] with N h
  intro D A hs ht Y hY b
  refine or_iff_not_imp_left.mpr ?_
  intro hh S hS hcard
  have hi := Nat.cast_le (α:=ℝ) |>.mpr (PeelReduction.le C N b Y A)
  have he : (Y.card:ℝ) ≤ 2*(S.card:ℝ) := by exact_mod_cast hcard
  exact h D A hs ht S (hS.trans hY) b (by linarith only [hh,hi,he])

end
end BalanceAlternative
