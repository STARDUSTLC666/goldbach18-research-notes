import GoldbachCensusAvoid
import GoldbachCensusLimited

/-!
# The exact minimum number of prime deletions and a common pool of additions
-/

namespace CensusPairs
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScale CensusBulk CensusScreen CensusAvoid CensusLimited CensusSelect
open FanFactor

def forced (N : ℕ) := (representations N).filter fun p => p ≤ N-p
def covers (N : ℕ) (D : Finset ℕ) :=
  D ⊆ original N ∧ ∀ p ∈ original N \ D, ∀ q ∈ original N \ D, p+q ≠ N

variable {C : ℝ} {N k : ℕ} {D A : Finset ℕ}

theorem covers_of (hs : Shape N D A) : covers N D :=
  ⟨EchoShape.deletion hs,fun p hp q hq =>
    hs.2.2.2 p (mem_union_left _ hp) q (mem_union_left _ hq)⟩

theorem minimum (hs : covers N D) : (forced N).card ≤ D.card := by
  have hi : forced N ⊆ D.image (EchoCap.key N) := by
    intro p hp
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    have hu := mem_Ioo.mp (mem_filter.mp hp).1
    by_cases hd : p ∈ D
    · exact mem_image.mpr ⟨p,hd,min_eq_left hle⟩
    have ht : N-p ∈ original N :=
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨hpr.one_lt,by omega⟩,hpr⟩
    have hh : N-p ∈ D := by
      by_contra hn
      exact hs.2 p (mem_sdiff.mpr ⟨hp,hd⟩) _ (mem_sdiff.mpr ⟨ht,hn⟩) (by omega)
    exact mem_image.mpr ⟨N-p,hh,by unfold EchoCap.key;omega⟩
  exact (card_le_card hi).trans card_image_le

theorem sufficient (hd : forced N ⊆ D) (hu : D ⊆ original N) : covers N D := by
  refine ⟨hu,?_⟩
  intro p hp q hq he
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
  rcases le_total p q with h|h
  · refine hp' (hd (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,?_⟩,by omega⟩))
    rw [show N-p=q by omega]
    exact (mem_filter.mp hq).2
  refine hq' (hd (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,?_⟩,by omega⟩))
  rw [show N-q=p by omega]
  exact (mem_filter.mp hp).2

theorem fill (hl : (forced N).card ≤ k) (hh : k ≤ (original N).card) :
    ∃ D, D.card = k ∧ covers N D := by
  have hf : forced N ⊆ original N := (filter_subset _ _).trans (filter_subset _ _)
  obtain ⟨D,hd,hu,he⟩ := exists_subsuperset_card_eq hf hl hh
  exact ⟨D,he,sufficient hd hu⟩

theorem alone (ha : A ⊆ usable C N) : CensusScreen.clean N A := by
  refine ⟨ha.trans (sdiff_subset.trans (CensusBulk.sub C N)),?_⟩
  intro x hx y hy he
  obtain ⟨hx,hb⟩ := mem_sdiff.mp (ha hx)
  have hu : y ∈ large C N := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (ha hy)).1).1
  exact hb (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,Or.inr (by rwa [show N-x=y by omega])⟩)

theorem separated (ha : A ⊆ usable C N) {p x : ℕ}
    (hp : p ∈ original N) (hx : x ∈ A) : x+p ≠ N := by
  intro he
  obtain ⟨hx,hn⟩ := mem_sdiff.mp (ha hx)
  refine hn (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,Or.inl ?_⟩)
  rw [show N-x=p by omega]
  exact (mem_filter.mp hp).2

theorem assemble (hd : covers N D) (ha : A ⊆ usable C N) (hk : D.card = A.card) :
    Shape N D A := by
  refine ⟨?_,?_,hk,?_⟩
  · intro p hp
    obtain ⟨hv,hpr⟩ := mem_filter.mp (hd.1 hp)
    exact ⟨hpr,(mem_Ioo.mp hv).2⟩
  · intro x hx
    obtain ⟨hv,hp⟩ := mem_filter.mp ((alone ha).1 hx)
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hv
    exact ⟨hl,hu,hp⟩
  intro _ x hx y hy
  rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with g|g
  · exact hd.2 _ h _ g
  · rw [add_comm]; exact separated ha (mem_sdiff.mp h).1 g
  · exact separated ha (mem_sdiff.mp g).1 h
  exact (alone ha).2 _ h _ g

end
end CensusPairs
