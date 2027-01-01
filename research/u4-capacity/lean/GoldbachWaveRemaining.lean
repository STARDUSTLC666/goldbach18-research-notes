import GoldbachWaveTarget

/-!
# One rank bound on one sharp sector is equivalent to the published U4 statement
-/

namespace WaveRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveRank WaveTarget OrbitBand MaskCapacity

def OneDisk (δ : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ q : ℕ, ∃ (_ : NeZero q), band N (log (log N)) q ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ U ⊆ D ∪ A, D.card ≤ U.card ∧
          (dimension q U z δ:ℝ) ≤ B*scale N

theorem necessary (h : Published) (δ : ℝ) : OneDisk δ := by
  intro C hc
  obtain ⟨B,H,hB,_,hw⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [OrbitBand.fine,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)] with N hq hn
  intro he D A hs ht
  obtain ⟨q,hq⟩ := hq
  have hz : NeZero q := ⟨hq.1.ne_zero⟩
  refine ⟨q,hz,hq,1,norm_one,D,subset_union_left,le_rfl,?_⟩
  have hi := hw N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
  exact (Nat.cast_le.mpr (WaveRank.upper q D 1 δ)).trans (hi.trans_eq (by unfold scale;ring))

theorem sufficient {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) (h : OneDisk δ) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hw⟩ := h C hc
  have hi : 0 < allowance C δ := WaveClean.pos hc _
  refine ⟨B+allowance C δ,by positivity,?_⟩
  filter_upwards [deficit hc hd hl,hw] with N hu hn
  intro he D A hs ht
  obtain ⟨q,hz,hq,z,hZ,U,hU,hk,h⟩ := hn he D A hs ht
  refine (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans hk)).trans ?_
  rw [add_mul]
  exact (hu D A hs ht q hz hq z hZ U hU).trans (add_le_add h le_rfl)

theorem exact_rank {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) : Published ↔ OneDisk δ :=
  ⟨fun h => necessary h δ,sufficient hd hl⟩

theorem fixed : Published ↔ OneDisk (1/100) := exact_rank (by norm_num) (by norm_num)

end
end WaveRemaining
