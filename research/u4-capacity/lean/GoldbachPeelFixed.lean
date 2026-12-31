import GoldbachPeelLoop

/-!
# The greatest surviving pair is reached after a finite number of rounds
-/

namespace PeelFixed
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PeelLoop

def limit (N b : ℕ) (X : State) := run N b (X.1.card + X.2.card) X

theorem fixed {N b : ℕ} {X : State} : step N b X = X ↔ closed N b X := by
  constructor
  · intro h n hn
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    rcases mem_union.mp hn with hn|hn
    · rw [← h₁] at hn
      exact (mem_filter.mp hn).2
    rw [← h₂] at hn
    exact (mem_filter.mp hn).2
  intro hc
  exact Prod.ext (filter_true_of_mem (fun n hn => hc n (mem_union_left _ hn)))
    (filter_true_of_mem (fun n hn => hc n (mem_union_right _ hn)))

theorem decreases (N b : ℕ) (X : State) :
    (step N b X).1 ⊆ X.1 ∧ (step N b X).2 ⊆ X.2 :=
  ⟨filter_subset _ _,filter_subset _ _⟩

theorem sub (N b i : ℕ) (X : State) :
    (run N b i X).1 ⊆ X.1 ∧ (run N b i X).2 ⊆ X.2 := by
  induction i with
  | zero => exact ⟨Subset.refl _,Subset.refl _⟩
  | succ i ih =>
    have he : run N b (i+1) X = step N b (run N b i X) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    obtain ⟨h₁,h₂⟩ := decreases N b (run N b i X)
    exact ⟨h₁.trans ih.1,h₂.trans ih.2⟩

theorem strict {N b : ℕ} {X : State} (hc : ¬closed N b X) :
    (step N b X).1.card + (step N b X).2.card < X.1.card + X.2.card := by
  obtain ⟨h₁,h₂⟩ := decreases N b X
  have hi := card_le_card h₁
  have hj := card_le_card h₂
  by_contra! h
  exact hc (fixed.mp (Prod.ext (eq_of_subset_of_card_le h₁ (by omega))
    (eq_of_subset_of_card_le h₂ (by omega))))

theorem done (N b i : ℕ) (X : State) (h : X.1.card + X.2.card ≤ i) :
    closed N b (run N b i X) := by
  induction i generalizing X with
  | zero =>
    change closed N b X
    by_contra hn
    have := strict hn
    omega
  | succ i ih =>
    have he : run N b (i+1) X = run N b i (step N b X) := Function.iterate_succ_apply _ _ _
    rw [he]
    by_cases hc : closed N b X
    · rw [fixed.mpr hc]
      rw [run,Function.iterate_fixed (fixed.mpr hc)]
      exact hc
    apply ih
    have := strict hc
    omega

theorem greatest (N b : ℕ) (X : State) :
    closed N b (limit N b X) ∧
    (limit N b X).1 ⊆ X.1 ∧ (limit N b X).2 ⊆ X.2 ∧
    ∀ Y : State, Y.1 ⊆ X.1 → Y.2 ⊆ X.2 → closed N b Y →
      Y.1 ⊆ (limit N b X).1 ∧ Y.2 ⊆ (limit N b X).2 :=
  ⟨done N b _ X le_rfl,(sub N b _ X).1,(sub N b _ X).2,
    fun _ hx hy hc => persists hx hy hc _⟩

end
end PeelFixed
