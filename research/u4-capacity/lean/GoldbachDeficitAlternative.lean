import GoldbachDeficitStable

/-!
# The joint residue condition on every half-sized subset in the remaining problem
-/

namespace DeficitAlternative
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitCertificate DeficitTail DeficitStable DeficitMoment DeficitBudget
  PeelLoop PeelLoss PairedAsymptotic

def resistant (N : ℕ) (U : Finset ℕ) : Prop :=
  ¬affordable N U ∧ deficit N 1 U < threshold N

def strong (N b : ℕ) (X : State) : Prop :=
  (∀ i, resistant N (run N b i X).1 ∧ resistant N (run N b i X).2) ∧
  common N b 1 1 X 0 0 (PeelFixed.limit N b X).1 (PeelFixed.limit N b X).2

def widespread (C : ℝ) (N b : ℕ) (Y A : Finset ℕ) : Prop :=
  ∀ S ⊆ Y, Y.card ≤ 2*S.card → strong N b (start C N S A)

def bound (C : ℝ) (b : ℕ) := PeelReduction.cost C b + 2 * constant C

theorem positive {C : ℝ} (hc : 0 ≤ C) (b : ℕ) : 0 < bound C b := by
  exact add_pos (PeelReduction.positive hc b) (mul_pos (by norm_num) (pos hc))

theorem necessary {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
    2 * constant C * scale N < U.card → resistant N U := by
  filter_upwards [DeficitCertificate.sharp hc,DeficitTail.global hc] with N hs hg
  intro D A h ht U hU hu
  refine ⟨fun ha => hu.not_ge (hs D A h ht U hU ha),hg D A h ht U hU ?_⟩
  have hf := MarkedUniform.scale_nonneg N
  have h₁ := mul_nonneg (DeficitRate.positive hc).le hf
  unfold constant at hu
  unfold DeficitUniform.constant
  linarith only [hu,h₁,hf]

theorem rounds {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b, bound C b * scale N < S.card → strong N b (start C N S A) := by
  filter_upwards [necessary hc,PeelReduction.any_round hc] with N hh hr
  intro D A hs ht S hS b hb
  let X := start C N S A
  have h (i : ℕ) : resistant N (run N b i X).1 ∧ resistant N (run N b i X).2 := by
    have h₀ := hr D A hs ht S hS b i
    have h₁ := PeelFixed.sub N b i X
    have h₂ : 2 * constant C * scale N < (PeelReduction.smaller (run N b i X):ℝ) := by
      unfold bound at hb
      unfold X
      linarith only [hb,h₀]
    rw [PeelReduction.smaller,Nat.cast_min,lt_min_iff] at h₂
    exact ⟨hh D A hs ht _ (Or.inl (h₁.1.trans hS)) h₂.1,
      hh D A hs ht _ (Or.inr (h₁.2.trans (filter_subset _ _))) h₂.2⟩
  have he (U : Finset ℕ) : fiber 1 0 U = U :=
    filter_true_of_mem fun n _ => Nat.mod_one n
  have hh' : resistant N (PeelFixed.limit N b X).1 ∧ resistant N (PeelFixed.limit N b X).2 :=
    h (X.1.card + X.2.card)
  have h₃ := persist (X:=X) (b:=b) (u:=0) (v:=0) (m:=1) (l:=1) (N:=N)
    (by rw [he]; exact hh'.1.2) (by rw [he]; exact hh'.2.2)
  rw [he,he] at h₃
  exact ⟨h,h₃⟩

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
end DeficitAlternative
