import GoldbachBalanceEvents

/-!
# A single set of exceptional primes for both columns, every time and every event
-/

namespace BalancePair
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalancePath BalanceEvents BalanceLevels DeficitBudget BalanceTail BalanceRobust
  PeelLoop PairedAsymptotic

def regular (N : ℕ) (U : Finset ℕ) : Prop :=
  scale N < U.card ∧ U.card ≤ N ∧ distance N 1 U < 2 * threshold N

def close (N : ℕ) (δ : ℝ) (p : ℕ) (R U : Finset ℕ) : Prop :=
  |mass U p R - R.card / ((p:ℝ)-1)| < 2 * δ + 1 / log N

def shared (N b : ℕ) (X : State) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ F ⊆ small N 1, F.card * δ^2 ≤ 2 * allowance N δ ∧
    ∀ p ∈ small N 1, p ∉ F → ∀ R ⊆ BalanceLocal.units p, ∀ i j,
      close N δ p R (run N b i X).1 ∧ close N δ p R (run N b j X).2

theorem simultaneous {N b : ℕ} {X : State} (h : Ready N)
    (hx : ∀ i, regular N (run N b i X).1 ∧ regular N (run N b i X).2) :
    shared N b X := by
  intro δ hd
  obtain ⟨h₁,h₂⟩ := BalanceChain.chains N b X
  obtain ⟨F,hF,hF',hf⟩ := trajectory h hd h₁ (fun i => ⟨(hx i).1.1,(hx i).1.2.1⟩)
    (fun i => (hx i).1.2.2)
  obtain ⟨G,hG,hG',hg⟩ := trajectory h hd h₂ (fun i => ⟨(hx i).2.1,(hx i).2.2.1⟩)
    (fun i => (hx i).2.2.2)
  refine ⟨F ∪ G,union_subset hF hG,?_,?_⟩
  · have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le F G)
    rw [Nat.cast_add] at hh
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg δ),hF',hG']
  intro p hp he R hr i j
  have h₃ := BalanceTune.primes N 1 p hp
  exact ⟨(BalanceEvents.bound _ h₃ hr).trans_lt (hf p hp (fun u => he (mem_union_left _ u)) i),
    (BalanceEvents.bound _ h₃ hr).trans_lt (hg p hp (fun u => he (mem_union_right _ u)) j)⟩

end
end BalancePair
