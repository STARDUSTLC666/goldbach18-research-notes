import GoldbachAnchorRoom

/-!
# Moving a small prime factor to an isolated product
-/

namespace AnchorSupply
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine AnchorScale AnchorRoom AnchorSieve MarkedUniform CensusRows

def guarded (N x : ℕ) : Prop := ∃ t ∈ (levelZ N).primesLE, t ∣ N-x

variable {C : ℝ} {N r : ℕ} {A : Finset ℕ}

theorem supply (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Fits C N A →
      ∀ r : ℕ, r.Prime → r ≤ small N → ∃ x, fresh N r A x ∧ guarded N x := by
  filter_upwards [AnchorScale.ready hc,plentiful hc] with N h hp
  intro he A hA r hr hl
  have hu := (Nat.cast_le (α:=ℝ) |>.mpr hl).trans (minor hc h).1
  let P := Ioc 0 ⌊sqrt N⌋₊
  let X := (mult A r).image fun n => n/r
  let Y := (smallLoss N A).image fun n => (N-n)/r
  have hw : (P ∪ remain he r ∪ X ∪ Y ∪ {edge N}).card < (edge N).primesLE.card := by
    have hx : X.card ≤ cap C N+1 := card_image_le.trans (quota hA hr hu)
    have hy : Y.card ≤ levelZ N*(cap C N+1) := card_image_le.trans (trim hc h hA)
    have hv : P.card = ⌊sqrt N⌋₊ := by simp [P]
    refine lt_of_le_of_lt ?_ (hp he r hr)
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add_right hv.le _)) hx)) hy))
      (card_singleton _).le)
  obtain ⟨s,hs,hn⟩ := not_subset.mp (mt card_le_card hw.not_ge)
  obtain ⟨hb,hs⟩ := Nat.mem_primesLE.mp hs
  simp only [mem_union,mem_singleton,not_or] at hn
  have hv : sqrt N < s := lt_of_not_ge fun hk =>
    hn.1.1.1.1 (mem_Ioc.mpr ⟨hs.pos,Nat.le_floor hk⟩)
  have hg := low_half hc h hl hb
  have ht : r*s < N := by omega
  have ha : guarded N (r*s) := by
    by_contra hh
    apply hn.1.1.1.2
    refine mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_ne hb hn.2),
      AnchorSieve.survives he hs ?_ ht.le ?_⟩
    · exact Nat.cast_lt (α:=ℝ) |>.mp ((minor hc h).2.1.trans_lt hv)
    exact fun p hq hdiv => hh ⟨p,hq,hdiv⟩
  refine ⟨r*s,⟨product hr hu hs hv ht,hg.ne,?_,?_⟩,ha⟩
  · intro hx
    exact hn.1.1.2 (mem_image.mpr ⟨r*s,mem_filter.mpr ⟨hx,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left s hr.pos⟩)
  intro hy
  obtain ⟨t,ht',hd⟩ := ha
  have hi : N-r*s ∈ smallLoss N A :=
    mem_biUnion.mpr ⟨t,ht',mem_filter.mpr ⟨hy,hd⟩⟩
  exact hn.1.2 (mem_image.mpr ⟨N-r*s,hi,by rw [show N-(N-r*s) = r*s by omega,
    Nat.mul_div_cancel_left s hr.pos]⟩)

end
end AnchorSupply
