import GoldbachPeelReduction

/-!
# Equivalent residual bound on the smaller side of the greatest closed pair
-/

namespace PeelRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths PackingMenu RootPacking RootReduction PairedAsymptotic OneSmall TauReduction

def caseBound (C M R : ℝ) (b j l g N : ℕ) (D A Z : Finset ℕ) : Prop :=
  ∃ P, packed C N D A P ∧
    ∃ I ⊆ moduli N, I.Nonempty ∧ ∃ J ⊆ moduli N, J.Nonempty ∧
      (hard C N (both N P I J Z) A → FreeRemaining.dense R b N (both N P I J Z) →
        BranchRemaining.deep C N j l D A (both N P I J Z) →
        (PeelReduction.leftSize C N g (both N P I J Z) A:ℝ) ≤ M * scale N)

def Claim (H R : ℝ) (k b j l g : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (RemainingCapacity.spread H N (residual C K k N B D A) →
          PatternRemaining.diffuse N (residual C K k N B D A) →
          ChoiceRemaining.diffuse N (residual C K k N B D A) →
          caseBound C M R b j l g N D A (residual C K k N B D A))

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (b j l g : ℕ) :
    Published ↔ Claim H R k b j l g := by
  rw [BranchRemaining.exact_remaining hh hk R b j l]
  constructor
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M,hK,hM,?_⟩
    filter_upwards [hu] with N hn
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    refine ⟨B,hB,hc',?_⟩
    intro h₁ h₂ h₃
    obtain ⟨P,hp,I,hi,hi',J,hj,hj',ha⟩ := hb h₁ h₂ h₃
    refine ⟨P,hp,I,hi,hi',J,hj,hj',?_⟩
    intro hhard hdense hdeep
    exact (Nat.cast_le.mpr (PeelReduction.le C N g _ A)).trans (ha hhard hdense hdeep)
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M + PeelReduction.cost C g,hK,add_pos hM (PeelReduction.positive hc g),?_⟩
    filter_upwards [hu,PeelReduction.after hc] with N hn hal
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    refine ⟨B,hB,hc',?_⟩
    intro h₁ h₂ h₃
    obtain ⟨P,hp,I,hi,hi',J,hj,hj',ha⟩ := hb h₁ h₂ h₃
    refine ⟨P,hp,I,hi,hi',J,hj,hj',?_⟩
    intro hhard hdense hdeep
    have hz : residual C K k N B D A ⊆ D :=
      fun _ hd => (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
    have hv : both N P I J (residual C K k N B D A) ⊆ D :=
      (filter_subset _ _).trans ((filter_subset _ _).trans hz)
    rw [add_mul]
    exact (hal D A hs ht _ hv g).trans (add_le_add (ha hhard hdense hdeep) le_rfl)

end
end PeelRemaining
