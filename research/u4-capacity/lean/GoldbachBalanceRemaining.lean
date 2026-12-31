import GoldbachBalanceAlternative

/-!
# The original U4 target is equivalent to the residual problem with shared distribution bounds
-/

namespace BalanceRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths PackingMenu RootPacking RootReduction PairedAsymptotic OneSmall TauReduction
  BalanceAlternative

def caseBound (C M R : ℝ) (b j l g N : ℕ) (D A Z : Finset ℕ) : Prop :=
  ∃ P, packed C N D A P ∧
    ∃ I ⊆ moduli N, I.Nonempty ∧ ∃ J ⊆ moduli N, J.Nonempty ∧
      (hard C N (both N P I J Z) A → FreeRemaining.dense R b N (both N P I J Z) →
        BranchRemaining.deep C N j l D A (both N P I J Z) →
        ProductAlternative.widespread C N g (both N P I J Z) A →
        DeficitAlternative.widespread C N g (both N P I J Z) A →
        widespread C N g (both N P I J Z) A →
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
  rw [DeficitRemaining.exact_remaining hh hk R b j l g]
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
    intro hhard hdense hdeep hw hv _
    exact ha hhard hdense hdeep hw hv
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,M + 2 * bound C g,hK,add_pos hM (mul_pos (by norm_num) (positive hc g)),?_⟩
    filter_upwards [hu,alternative hc] with N hn hal
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    refine ⟨B,hB,hc',?_⟩
    intro h₁ h₂ h₃
    obtain ⟨P,hp,I,hi,hi',J,hj,hj',ha⟩ := hb h₁ h₂ h₃
    refine ⟨P,hp,I,hi,hi',J,hj,hj',?_⟩
    intro hhard hdense hdeep hw hv₀
    have hz : residual C K k N B D A ⊆ D :=
      fun _ hd => (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
    have hv : both N P I J (residual C K k N B D A) ⊆ D :=
      (filter_subset _ _).trans ((filter_subset _ _).trans hz)
    have h₀ := MarkedUniform.scale_nonneg N
    rw [add_mul]
    rcases hal D A hs ht _ hv g with hsmall|hwide
    · exact hsmall.trans (le_add_of_nonneg_left (mul_nonneg hM.le h₀))
    exact (ha hhard hdense hdeep hw hv₀ hwide).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (positive hc g).le) h₀))

end
end BalanceRemaining
