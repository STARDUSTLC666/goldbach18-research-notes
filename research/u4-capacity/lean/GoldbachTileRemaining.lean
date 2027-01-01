import GoldbachTileMain

/-!
# The exact remaining count on a fixed amplitude window
-/

namespace TileRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TilePrimes TileParts TileSupply TileCommon TileLift TileAverage TileCut TileFixed MaskCapacity

def Every : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ I : Finset ℕ, Menu N I → ∀ g : ℕ → ℕ, palette N g A →
    ∃ f T, matched C N D A I f g T ∧
      ∃ p : ℕ, ∃ (_ : NeZero p), OrbitBand.band N (log (log N)) p ∧
        ∀ q ∈ I, regular (volume C N) p T cells (paired f q) ∧
          ∀ S : Lists p, sparse p T 1224 S →
            volume C N * (number (volume C N) T cells (paired f q) S:ℝ) ≤ B * N * base N

def Single : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∃ I f g T, matched C N D A I f g T ∧ ∃ q ∈ I,
      ∃ p : ℕ, ∃ (_ : NeZero p), OrbitBand.band N (log (log N)) p ∧
        regular (volume C N) p T cells (paired f q) ∧
        ∃ S : Lists p, sparse p T 1224 S ∧
          volume C N * (number (volume C N) T cells (paired f q) S:ℝ) ≤ B * N * base N

theorem necessary (h : Published) : Every := by
  intro C hc
  obtain ⟨B,H,hB,_,hw⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [TileMain.simultaneous hc,ProfileSquares.asymptotics,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)]
    with N hu ha hn
  intro he D A hs ht I hi g hj
  obtain ⟨P,_,hP⟩ := hu D A hs ht
  obtain ⟨T,hT,_,p,_,hz,hp,hr⟩ := hP I hi g hj
  refine ⟨lift P,T,hT,p,hz,hp,fun q hq => ⟨(hr q hq).1,fun S _ => ?_⟩⟩
  have h₀ := hw N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
  have hh : (A.card:ℝ) ≤ B * scale N :=
    (hs.2.2.1 ▸ h₀ : (A.card:ℝ) ≤ _).trans_eq (by unfold scale;ring)
  have hd := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) p)
  rw [← base_scale] at hd
  have h₁ := ha.2.1
  have hg := mul_le_mul_of_nonneg_right hp.2.2.2.2
    (mul_nonneg hB.le (base_nonneg h₁))
  refine (count_bound (TileParts.split hs hT hq).1 _ S).trans ?_
  linarith only [hd,hg]

theorem choose (h : Every) : Single := by
  intro C hc
  obtain ⟨B,hB,hw⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hw,ProfileSquares.asymptotics] with N h hn
  intro he D A hs ht
  obtain ⟨hi,hj⟩ := TileSupply.nonempty (A:=A) hn.1 hn.2.1 hn.2.2.1
  obtain ⟨f,T,hT,p,hz,hp,hu⟩ := h he D A hs ht _ hi _ hj
  obtain ⟨hr,hc⟩ := hu 1 (mem_singleton_self _)
  have hem : sparse p T 1224 (fun _ => ∅) := by simp [sparse];positivity
  exact ⟨_,f,_,T,hT,1,mem_singleton_self _,p,hz,hp,hr,_,hem,hc _ hem⟩

theorem sufficient (h : Single) : Published := by
  apply OrbitCriterion.sufficient
  intro C hc
  obtain ⟨B,hB,hw⟩ := h C hc
  have := TileFixed.pos hc
  refine ⟨4896*B+penalty C,by positivity,?_⟩
  filter_upwards [hw,TileBudget.control hc,TileVolume.size hc] with N h hb hm
  intro he D A hs ht
  obtain ⟨I,f,g,T,hT,q,hq,p,hz,hp,hr,S,hS,hu⟩ := h he D A hs ht
  obtain ⟨hf,hg⟩ := TileParts.split hs hT hq
  refine ⟨p,hz,hp,?_⟩
  have ht' := TileFixed.recover hs (hb D A hs ht) hp.1 (Nat.cast_le.mp hp.2.2.1)
    hm.1 hf hg hr hS
  linarith only [ht',hu]

theorem exact_single : Published ↔ Single := ⟨fun h => choose (necessary h),sufficient⟩

theorem exact_every : Published ↔ Every := ⟨necessary,fun h => sufficient (choose h)⟩

end
end TileRemaining
