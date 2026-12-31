import GoldbachRareNearby
import GoldbachRareRun

/-!
# The pointwise U4 bound for the remaining sparse family
-/

namespace RareRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open ProfileDivisors ProfileTransfer RootLengths PackingMenu RootPacking RootReduction
  OneSmall TauReduction BalanceRemaining RareShared RareNearby

def restricted (t N : ℕ) (D : Finset ℕ) : Prop :=
  RarePowers.weak N ∧ N ∈ holes N D ∧ holes N D ⊆ RareMean.targets N ∧
    ((holes N D).card:ℝ) ≤ N/(log N)^t

def Claim (H R : ℝ) (k b j l g t : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → restricted t N D →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (RemainingCapacity.spread H N (residual C K k N B D A) →
          PatternRemaining.diffuse N (residual C K k N B D A) →
          ChoiceRemaining.diffuse N (residual C K k N B D A) →
          BalanceRemaining.caseBound C M R b j l g N D A (residual C K k N B D A))

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (b j l g t : ℕ) :
    Published ↔ Claim H R k b j l g t := by
  rw [BalanceRemaining.exact_remaining hh hk R b j l g]
  constructor
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu] with N hn
    intro he D A hs ht _
    exact hn he D A hs ht
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu,nearby hc t,RareSparse.obstruction hc] with N hn hf hw
    intro he D A hs ht
    exact hn he D A hs ht ⟨(hw he D A hs ht).1,hf he D A hs ht⟩

end
end RareRemaining
