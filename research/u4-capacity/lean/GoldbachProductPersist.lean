import GoldbachProductRich

/-!
# The same prime set works simultaneously in every pair of pruning rounds
-/

namespace ProductPersist
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidScale PeelLoop PeelLoss ProductThreshold ProductPair ProductScarce
  PairedAsymptotic EulerBounds

def throughout (N b k : ℕ) (X : State) :=
  (primes N).filter fun p => ∀ i j : ℕ,
    (scarce N k (run N b i X).1 (run N b j X).2 p).card < k

theorem nested {N k : ℕ} {X Y A B : Finset ℕ} (hx : X ⊆ A) (hy : Y ⊆ B) (p : ℕ) :
    scarce N k A B p ⊆ scarce N k X Y p := by
  intro r hr
  obtain ⟨hr,hr',hh⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨hr,hr',le_trans (mul_le_mul_of_nonneg_left (min_le_min ?_ ?_)
    (Nat.cast_nonneg k)) hh⟩
  · exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hx))
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hy))

theorem exactly (N b k : ℕ) (X : State) :
    throughout N b k X = rich N k (PeelFixed.limit N b X).1 (PeelFixed.limit N b X).2 := by
  obtain ⟨h,h₁,h₂,_⟩ := PeelFixed.greatest N b X
  have hi := persists (N:=N) h₁ h₂ h
  ext p
  rw [throughout,rich,mem_filter,mem_filter]
  refine and_congr_right fun _ => ⟨fun hh => hh _ _,?_⟩
  intro hh i j
  exact lt_of_le_of_lt (card_le_card (nested (hi i).1 (hi j).2 p)) hh

theorem many {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S ⊆ D, ∀ b : ℕ, constant C b * scale N < S.card →
    ∀ k : ℕ, 1 ≤ k → 10*(k:ℝ) ≤ log (log N) →
    let B := throughout N b k (start C N S A)
    log (log N) * E (primes N) ^ k < log N * E B ^ k ∧
      (log N / log (log N))^(k-1) < (2048*(1 + log ((B.card:ℝ)+1)))^k := by
  filter_upwards [ProductRich.necessary hc,ProductRich.count hc] with N he hn
  intro D A hs ht S hS b hb k hk hk' B
  let X := start C N S A
  let i := X.1.card + X.2.card
  unfold B
  rw [exactly]
  exact ⟨he D A hs ht S hS b hb i i k hk hk',hn D A hs ht S hS b hb i i k hk hk'⟩

end
end ProductPersist
