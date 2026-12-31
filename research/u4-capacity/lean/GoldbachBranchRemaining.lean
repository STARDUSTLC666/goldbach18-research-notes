import GoldbachMassCells

/-!
# Reduction to large subsets supporting a common family of matched residue classes
-/

namespace BranchRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths PackingMenu RootPacking RootReduction PairedAsymptotic OneSmall TauReduction
  BranchPacking

def deep (C : ℝ) (N j l : ℕ) (D A Y : Finset ℕ) : Prop :=
  ∃ V f, layer C N D A V f ∧ ∀ U ⊆ Y, Y.card ≤ 2*U.card →
    (log N)^j < ((BranchTree.roots N j l (U ∩ V)).card:ℝ) ∧
      supported C N (U ∩ V) A f ∧ MassCells.typical N j (U ∩ V)

def factor (C : ℝ) (j l : ℕ) :=
  2 * max (threshold C j l) (MassCells.limit C j + 26)

theorem alternative {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ Y ⊆ D, ∀ j l : ℕ, (Y.card:ℝ) ≤ factor C j l * scale N ∨ deep C N j l D A Y := by
  filter_upwards [supply hc,BranchPacking.large hc,MassCells.most hc] with N hs hl hm
  intro he D A hshape ht Y hy j l
  refine or_iff_not_imp_left.mpr ?_
  intro h
  obtain ⟨V,f,hv⟩ := hs D A hshape ht
  refine ⟨V,f,hv,?_⟩
  intro U hu hle
  have hh : (Y.card:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast hle
  unfold factor at h
  have hf := MarkedUniform.scale_nonneg N
  have h₁ : threshold C j l * scale N < U.card := by
    have h' := mul_le_mul_of_nonneg_right
      (le_max_left (threshold C j l) (MassCells.limit C j + 26)) hf
    linarith only [hh,h,h']
  obtain ⟨hroot,hcell⟩ := hl he D A hshape ht V f hv U (hu.trans hy) j l h₁
  refine ⟨hroot,hcell,hm he D A hshape ht _ (Or.inl (inter_subset_right.trans hv.1))
    (fun n hn => hv.2.2.1 n (mem_inter.mp hn).2) j ?_⟩
  have hsub : U ⊆ (U ∩ V) ∪ (D \ V) := by
    intro n hn
    by_cases hn' : n ∈ V
    · exact mem_union_left _ (mem_inter.mpr ⟨hn,hn'⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy (hu hn),hn'⟩)
  have h₂ : (U.card:ℝ) ≤ (U ∩ V).card + ((D \ V).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h₃ := mul_le_mul_of_nonneg_right
    (le_max_right (threshold C j l) (MassCells.limit C j + 26)) hf
  linarith only [hh,h,h₂,h₃,hv.2.1]

def caseBound (C M R : ℝ) (b j l N : ℕ) (D A Z : Finset ℕ) : Prop :=
  ∃ P, packed C N D A P ∧
    ∃ I ⊆ moduli N, I.Nonempty ∧ ∃ J ⊆ moduli N, J.Nonempty ∧
      (hard C N (both N P I J Z) A → FreeRemaining.dense R b N (both N P I J Z) →
        deep C N j l D A (both N P I J Z) →
        ((both N P I J Z).card:ℝ) ≤ M * scale N)

def Claim (H R : ℝ) (k b j l : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, MarkedKernel.cost B ≤ K ∧
        (RemainingCapacity.spread H N (residual C K k N B D A) →
          PatternRemaining.diffuse N (residual C K k N B D A) →
          ChoiceRemaining.diffuse N (residual C K k N B D A) →
          caseBound C M R b j l N D A (residual C K k N B D A))

theorem exact_remaining {H : ℝ} (hh : 0 ≤ H) {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (b j l : ℕ) :
    Published ↔ Claim H R k b j l := by
  rw [FreeRemaining.exact_remaining hh hk R b]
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
    exact ⟨P,hp,I,hi,hi',J,hj,hj',fun hard' dense' _ => ha hard' dense'⟩
  · intro h C hc
    obtain ⟨K,M,hK,hM,hu⟩ := h C hc
    refine ⟨K,max M (factor C j l),hK,hM.trans_le (le_max_left _ _),?_⟩
    filter_upwards [hu,alternative hc] with N hn hal
    intro he D A hs ht
    obtain ⟨B,hB,hc',hb⟩ := hn he D A hs ht
    refine ⟨B,hB,hc',?_⟩
    intro h₁ h₂ h₃
    obtain ⟨P,hp,I,hi,hi',J,hj,hj',ha⟩ := hb h₁ h₂ h₃
    refine ⟨P,hp,I,hi,hi',J,hj,hj',?_⟩
    intro hhard hdense
    have hz : residual C K k N B D A ⊆ D :=
      fun _ hd => (Restorable.free_iff.mp (rest_sub (mem_filter.mp hd).1)).1
    have hv : both N P I J (residual C K k N B D A) ⊆ D :=
      (filter_subset _ _).trans ((filter_subset _ _).trans hz)
    have hf := MarkedUniform.scale_nonneg N
    rcases hal he D A hs ht _ hv j l with h|h
    · exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf)
    exact (ha hhard hdense h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)

end
end BranchRemaining
