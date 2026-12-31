import GoldbachFreeRich

/-!
# The remaining case with robust residue requirements on the retained rows
-/

namespace FreeRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths PackingMenu RootPacking RootReduction PairedAsymptotic OneSmall TauReduction
  FreeThreshold FreeRich

def dense (J : ℝ) (b N : ℕ) (V : Finset ℕ) : Prop :=
  ∀ U ⊆ V, V.card ≤ 2*U.card → ¬ economical J N U ∧
    (log N)^b < ((rich N b U).card:ℝ)

def factor (C J : ℝ) (b : ℕ) :=
  2 * max (FreeThreshold.constant C J) (FreeRich.bound C b)

theorem alternative {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V ⊆ D, ∀ J : ℝ, ∀ b : ℕ, (V.card:ℝ) ≤ factor C J b * scale N ∨ dense J b N V := by
  filter_upwards [FreeThreshold.sharp hc,FreeRich.few hc] with N h₁ h₂
  intro he D A hs ht V hv J b
  refine or_iff_not_imp_left.mpr ?_
  intro h U hu hle
  have hh : (V.card:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast hle
  have h₃ : ¬(U.card:ℝ) ≤ max (FreeThreshold.constant C J) (FreeRich.bound C b) * scale N := by
    intro ha
    apply h
    rw [factor,mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hf := MarkedUniform.scale_nonneg N
  exact ⟨fun hx => h₃ ((h₁ D A hs ht U (hu.trans hv) J hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)),
    lt_of_not_ge fun hx => h₃ ((h₂ he D A hs ht U (hu.trans hv) b hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hf))⟩

def caseBound (C M R : ℝ) (b N : ℕ) (D A Z : Finset ℕ) : Prop :=
  ∃ P, packed C N D A P ∧
    ∃ I ⊆ moduli N, I.Nonempty ∧ ∃ J ⊆ moduli N, J.Nonempty ∧
      (hard C N (both N P I J Z) A → dense R b N (both N P I J Z) →
        ((both N P I J Z).card:ℝ) ≤ M * scale N)

def Claim (H R : ℝ) (k b : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (RemainingCapacity.spread H N (residual C K k N B D A) →
          PatternRemaining.diffuse N (residual C K k N B D A) →
          ChoiceRemaining.diffuse N (residual C K k N B D A) →
          caseBound C M R b N D A (residual C K k N B D A))

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (b : ℕ) :
    Published ↔ Claim H R k b := by
  rw [RootRemaining.exact_remaining hh hk]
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
    exact ⟨P,hp,I,hi,hi',J,hj,hj',fun hard' _ => ha hard'⟩
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,max M (factor C R b),hK,hM.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hu,alternative hc] with N hn hal
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    refine ⟨B,hB,hc',?_⟩
    intro h₁ h₂ h₃
    obtain ⟨P,hp,I,hi,hi',J,hj,hj',ha⟩ := hb h₁ h₂ h₃
    refine ⟨P,hp,I,hi,hi',J,hj,hj',?_⟩
    intro hhard
    have hz : residual C K k N B D A ⊆ D :=
      fun _ hd => (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
    have hv : both N P I J (residual C K k N B D A) ⊆ D :=
      (filter_subset _ _).trans ((filter_subset _ _).trans hz)
    have hf := MarkedUniform.scale_nonneg N
    rcases hal he D A hs ht _ hv R b with h|h
    · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf)
    exact (ha hhard h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)

end
end FreeRemaining
