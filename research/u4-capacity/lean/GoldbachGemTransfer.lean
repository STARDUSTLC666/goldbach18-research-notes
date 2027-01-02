import GoldbachGemDetector
import GoldbachGemInput

/-!
# From a few-pair count to the targets missed by all the specified tests
-/

namespace GemTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open GemInput GemDetector

def block (P : ℕ → Prop) (X : ℕ) : Finset ℤ :=
  ((Icc X (2*X)).filter P).map natEmbedding

theorem count_eq (n : ℕ) : goldbachRepresentations n = (representations n).card := by
  unfold goldbachRepresentations representations paired original
  congr 1
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioo]
  constructor
  · rintro ⟨⟨hp,_⟩,h₁,h₂⟩
    have := h₂.pos
    exact ⟨⟨⟨by omega,by omega⟩,h₁⟩,h₂⟩
  · rintro ⟨⟨⟨hp,hu⟩,h₁⟩,h₂⟩
    exact ⟨⟨hp,hu.le⟩,h₁,h₂⟩

theorem cardinal (P : ℕ → Prop) (X : ℕ) :
    (block P X).card = ((Icc X (2*X)).filter P).card := card_map natEmbedding

theorem mono {P Q : ℕ → Prop} (X : ℕ) (h : ∀ n, P n → Q n) :
    block P X ⊆ block Q X := by
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_map.mp hz
  obtain ⟨hu,hp⟩ := mem_filter.mp hn
  exact mem_map.mpr ⟨n,mem_filter.mpr ⟨hu,h n hp⟩,rfl⟩

theorem transfer {P : ℕ → Prop} {b : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, P n → scarce b n) :
    ∀ᶠ X : ℕ in atTop, block P X ⊆ fewSums X b := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop M] with X hx
  intro z hz
  obtain ⟨n,hn,rfl⟩ := mem_map.mp hz
  obtain ⟨hu,hp⟩ := mem_filter.mp hn
  obtain ⟨he,hr⟩ := hM n (hx.trans (mem_Icc.mp hu).1) hp
  refine mem_map.mpr ⟨n,mem_filter.mpr ⟨hu,he,?_⟩,rfl⟩
  rw [count_eq]
  exact hr.le

theorem inclusion {C b : ℝ} (hc : 0 ≤ C) (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop,
      block (PairFrequency.admissible C) X ⊆ block (hidden b C) X ∧
      block (hidden b C) X ⊆ fewSums X b := by
  filter_upwards [transfer (necessary hb hc)] with X h
  exact ⟨mono X (include_all b C),h⟩

theorem direct {C b : ℝ} (hc : 0 ≤ C) (hb : 0 < b) :
    ∀ᶠ X : ℕ in atTop, block (PairFrequency.admissible C) X ⊆ fewSums X b := by
  filter_upwards [inclusion hc hb] with X h
  exact h.1.trans h.2

end
end GemTransfer
