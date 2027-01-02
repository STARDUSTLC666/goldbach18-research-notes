import GoldbachGemTransfer
import GoldbachGemBasis

/-!
# Few targets, many additive coincidences and small generating subsets
-/

namespace GemResult
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open GemInput GemDetector GemTransfer GemBasis

def profile (t c D : ℝ) (X : ℕ) (A : Finset ℤ) : Prop :=
  (A.card:ℝ) ≤ (X:ℝ)^t * logScale X^D ∧
  ∀ k : ℕ, 0 < k → growthWindow X c k →
    ∀ S : Finset ℤ, S ⊆ A →
      compressed t (D+11*(k:ℝ)) X k S ∧
      ((∀ n ∈ S, 4*n ≤ 5*(X:ℤ)) → compressed t (D+10*(k:ℝ)) X k S)

variable {t c D b C : ℝ} {X : ℕ} {A : Finset ℤ}

theorem inherit_profile (hx : 1 ≤ X) (ha : A ⊆ fewSums X b)
    (hc : ((fewSums X b).card:ℝ) ≤ (X:ℝ)^t * logScale X^D)
    (he : ∀ k : ℕ, 0 < k → growthWindow X c k → ∀ B : Finset ℤ, B.Nonempty →
      (B ⊆ fewSums X b → energyLower t (D+11*(k:ℝ)) X k B) ∧
      (B ⊆ sumQuarter X b 0 → energyLower t (D+10*(k:ℝ)) X k B)) :
    profile t c D X A := by
  refine ⟨(Nat.cast_le.mpr (card_le_card ha)).trans hc,?_⟩
  intro k hk hg S hs
  refine ⟨shrink hx hk (fun B hb hu => (he k hk hg B hb).1 ((hu.trans hs).trans ha)),?_⟩
  intro hq
  apply shrink hx hk
  intro B hb hu
  apply (he k hk hg B hb).2
  intro n hn
  have hf := ha (hs (hu hn))
  have hv := hq n (hu hn)
  refine mem_filter.mpr ⟨hf,?_⟩
  obtain ⟨m,hm,rfl⟩ := mem_map.mp hf
  have hh := (mem_Icc.mp (mem_filter.mp hm).1).1
  change 4*(m:ℤ) ≤ 5*(X:ℤ) at hv
  change 0*(X:ℤ) ≤ 4*((m:ℤ)-X) ∧ 4*((m:ℤ)-X) ≤ (0+1)*(X:ℤ)
  omega

theorem transfer (h : SumEndpoint t) :
    ∃ b c D : ℝ, 0 < b ∧ 0 < c ∧ 0 < D ∧
      (∀ᶠ X : ℕ in atTop, profile t c D X (fewSums X b)) ∧
      ∀ C : ℝ, 0 ≤ C → ∀ᶠ X : ℕ in atTop,
        block (PairFrequency.admissible C) X ⊆ block (hidden b C) X ∧
        block (hidden b C) X ⊆ fewSums X b ∧
        profile t c D X (block (hidden b C) X) ∧
        profile t c D X (block (PairFrequency.admissible C) X) := by
  obtain ⟨b,c,D,_,hb,hc,hd,_,hu,he⟩ := h
  refine ⟨b,c,D,hb,hc,hd,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1,hu,he] with X hx h₁ h₂
    exact inherit_profile hx (Subset.refl _) h₁.1 h₂
  intro C hC
  filter_upwards [eventually_ge_atTop 1,hu,he,inclusion hC hb] with X hx h₁ h₂ hi
  exact ⟨hi.1,hi.2,inherit_profile hx hi.2 h₁.1 h₂,
    inherit_profile hx (hi.1.trans hi.2) h₁.1 h₂⟩

theorem endpoint (h : SumEndpoint (29/225)) :
    ∃ b c D : ℝ, 0 < b ∧ 0 < c ∧ 0 < D ∧
      ∀ C : ℝ, 0 ≤ C → ∀ᶠ X : ℕ in atTop,
        profile (29/225) c D X (block (hidden b C) X) ∧
        profile (29/225) c D X (block (PairFrequency.admissible C) X) := by
  obtain ⟨b,c,D,hb,hc,hd,_,hf⟩ := transfer h
  refine ⟨b,c,D,hb,hc,hd,fun C hC => ?_⟩
  filter_upwards [hf C hC] with X hx
  exact hx.2.2

end
end GemResult
