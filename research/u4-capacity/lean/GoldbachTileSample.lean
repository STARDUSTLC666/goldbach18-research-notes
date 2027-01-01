import GoldbachTileFixed

/-!
# A rank and energy bound for arbitrary selections within the column budget
-/

namespace TileSample
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSize TilePartition TileSupply TileParts TileColumns MaskCapacity OrbitSquare TileBudget

def thin (T : Finset Table) (V : Finset ℕ) :=
  V ⊆ cover T ∧ ∀ b ∈ T, (V ∩ cells b).card ≤ b.2.card

variable {N p q : ℕ} {C : ℝ} {D A I V : Finset ℕ} {T : Finset Table}
  {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ}

theorem count (h : thin T V) : V.card ≤ columns T := by
  have hu : V ⊆ T.biUnion (fun b => V ∩ cells b) := by
    intro a ha
    obtain ⟨b,hb,hc⟩ := mem_biUnion.mp (h.1 ha)
    exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨ha,hc⟩⟩
  exact ((card_le_card hu).trans card_biUnion_le).trans (sum_le_sum h.2)

theorem rank (hr : 0 < rows C N) (hs : Shape N D A) (hk : Capacity C N D)
    (ht : matched C N D A I f g T) (hq : q ∈ I) (hv : thin T V)
    (p : ℕ) [NeZero p] (z : ℂ) (δ : ℝ) :
    (WaveRank.dimension p (V ∪ V.image (f q)) z δ:ℝ) ≤ 2 * coefficient C * scale N := by
  have h := (WaveRank.upper p (V ∪ V.image (f q)) z δ).trans (card_union_le _ _)
  rw [(ht.2.1.restrict hv.1).size hq] at h
  have he := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add] at he
  linarith only [he,(Nat.cast_le.mpr (count hv)).trans (TileColumns.count hr hs hk ht.1)]

theorem energy [NeZero p] (hc : 0 ≤ C) (hl' : 1 ≤ log N) (hr : 0 < rows C N) (hs : Shape N D A) (hk : Capacity C N D)
    (hb : Control C N D A) (hp : OrbitBand.band N (log (log N)) p)
    (ht : matched C N D A I f g T) (hq : q ∈ I) (hv : thin T V) :
    unweighted p (V.image (f q)) V ≤
      (2*coefficient C+4*WaveDiagonal.charge C) * N * base N := by
  have hf := ht.2.1.restrict hv.1
  have h := (abs_le.mp (subset_energy hs hb (Nat.cast_le.mp hp.2.2.1)
    (hv.1.trans ht.1.sub) (hf.sub hq) (p:=p))).2
  rw [hf.size hq] at h
  have hl := (Nat.cast_le.mpr (count hv)).trans (TileColumns.count hr hs hk ht.1)
  have hh : (p.totient:ℝ)*V.card ≤ coefficient C * N * base N := by
    have hu := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le p))
      hl (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hk' := mul_nonneg (TileColumns.pos hc).le (base_nonneg hl')
    rw [← base_scale] at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hp.2.2.2.2 hk']
  unfold bound at h
  linarith only [h,hh]

end
end TileSample
