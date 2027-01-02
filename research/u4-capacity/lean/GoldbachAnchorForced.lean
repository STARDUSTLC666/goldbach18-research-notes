import GoldbachAnchorCount

/-!
# Individual compulsory additions and prime deletions
-/

namespace AnchorForced
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorDepth AnchorCount AnchorScale CensusRows CensusScreen

def fixed (C : ℝ) (N : ℕ) := (coreSet C N).filter fun x =>
  ¬(N-x ∈ columns N ∧ small N < (N-x).minFac)

def primesOut (C : ℝ) (N : ℕ) := (original N).filter fun p => deep C N (N-p)

variable {N x p : ℕ} {C : ℝ} {D A : Finset ℕ}

theorem clean_fixed (h : Ready C N) (hc : 0 ≤ C) :
    clean N (fixed C N) := by
  have hd {x : ℕ} (hx : x ∈ fixed C N) := member.mp (mem_filter.mp hx).1
  refine ⟨fun _ hx => (hd hx).1,?_⟩
  intro x hx y hy he
  apply (mem_filter.mp hx).2
  rw [show N-x = y by omega]
  exact ⟨(hd hy).1,Nat.cast_lt (α:=ℝ) |>.mp
    ((AnchorDepth.bounds hc h).1.trans_lt (hd hy).2.2)⟩

theorem must (h : Fits C N A) (hx : x ∈ fixed C N) (ha : x ∉ A) :
    EchoCap.key N x ∈ missing C N A := by
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  have hl := (mem_Ioo.mp (mem_filter.mp (member.mp hx).1).1).2
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,?_⟩
  rintro hy
  obtain ⟨y,hy,hk⟩ := mem_image.mp hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have hv := h.1.1 hy
  have ht := (mem_Ioo.mp (mem_filter.mp hv).1).2
  rcases (key_same ht hl).mp hk with he|he
  · exact ha (he ▸ hy)
  apply hb
  rw [show N-x=y by omega]
  exact ⟨hv,lt_of_not_ge fun hv' => hn (mem_filter.mpr ⟨hv,Or.inl hv'⟩)⟩

theorem unpaid (hc : 0 ≤ C) (h : Ready C N) (hf : Fits C N A) :
    (fixed C N \ A).card ≤ (missing C N A).card := by
  apply card_le_card_of_injOn (EchoCap.key N)
  · exact fun x hx => must hf (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  exact (inj (clean_fixed h hc)).mono (fun _ hx => (mem_sdiff.mp hx).1)

theorem prime_link (hp : p ∈ primesOut C N) : N-p ∈ fixed C N := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hv,hpr⟩ := mem_filter.mp hp
  have hl := (mem_Ioo.mp hv).2
  refine mem_filter.mpr ⟨member.mpr hd,?_⟩
  rw [show N-(N-p)=p by omega]
  exact fun h => (mem_filter.mp h.1).2 hpr

theorem miss_delete (hs : Shape N D A) (C : ℝ) :
    (primesOut C N \ D).card ≤ (fixed C N \ A).card := by
  apply card_le_card_of_injOn (fun n => N-n)
  · intro n hn
    change N-n ∈ fixed C N \ A
    obtain ⟨hp,hd⟩ := mem_sdiff.mp hn
    have hu := (mem_filter.mp hp).1
    have hl := (mem_Ioo.mp (mem_filter.mp hu).1).2
    refine mem_sdiff.mpr ⟨prime_link hp,fun ha => ?_⟩
    exact hs.2.2.2 _ (mem_union_left _ (mem_sdiff.mpr ⟨hu,hd⟩)) _
      (mem_union_right _ ha) (by omega)
  intro i hi j hj he
  change N-i=N-j at he
  have h₁ := (mem_Ioo.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hi).1).1).1).2
  have h₂ := (mem_Ioo.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hj).1).1).1).2
  omega

theorem loss (hc : 0 ≤ C) (h : Ready C N) (hs : Shape N D A)
    (ht : FanFactor.Principal C N D A) :
    D.card + (fixed C N \ A).card ≤ AnchorCount.maximum C N ∧
    D.card + (primesOut C N \ D).card ≤ AnchorCount.maximum C N := by
  have hf := project hs ht
  have hh := (Nat.add_le_add_left (unpaid hc h hf) A.card).trans (AnchorCount.bound hf)
  rw [hs.2.2.1]
  exact ⟨hh,(Nat.add_le_add_left (miss_delete hs C) A.card).trans hh⟩

end
end AnchorForced
