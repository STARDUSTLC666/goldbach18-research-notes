import GoldbachFanPrune

/-!
# The complete cost of iterative pruning has the U4 order
-/

namespace FanBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanRows FanGlobal FanPrime FanPool FanMeter FanPrune TilePartition TileBlock TileSize TilePrimes

def rate (N : ℕ) := log (log N) / log N
def charge (C : ℝ) := 128*(C+2)+280
def catalog (C : ℝ) := pool (C+2)
def other (x : ℕ) := x / x.minFac
def robust (C : ℝ) (N : ℕ) := dense (rate N) Nat.minFac other (catalog C N)

theorem scaled {N : ℕ} (hl : 1 ≤ log N) : rate N * V N = scale N := by
  unfold rate V J scale
  field_simp

theorem cost {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
    ∀ U ⊆ A, ∀ f g : ℕ → ℕ,
      2 * potential (rate N) f g (catalog C N) U ≤ charge C * scale N := by
  filter_upwards [ProfileSquares.asymptotics,ready (C+2),outside hc,
    total (by positivity : 0 ≤ C+2) (b:=2) ⟨by norm_num,le_rfl⟩] with N hn h hh hr
  intro D A hs ht U hu f g
  have hp := hn.2.1
  have he := hn.2.2.1
  have hd := zero_lt_one.trans_le hp
  have hj := (FanScale.positive hn.1 hp).le
  have hv : J N ≤ V N := le_mul_of_one_le_left hj he
  have hl : 0 ≤ rate N := div_nonneg (zero_le_one.trans he) hd.le
  have ha : rate N * (catalog C N).card ≤ (32*(C+2)+64)*scale N := by
    rw [← scaled hp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [hv,hr.2,FanPool.size h.1] :
        ((pool (C+2) N).card:ℝ) ≤ (32*(C+2)+64)*V N) hl
  have hx : ((U \ catalog C N).card:ℝ) ≤ 12*scale N := by
    refine (Nat.cast_le.mpr (card_le_card
      (show U \ catalog C N ⊆ A \ pool (C+2) N from fun _ hx =>
        Finset.mem_sdiff.mpr ⟨hu (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩))).trans ?_
    apply le_of_mul_le_mul_right _ hd
    refine (hh D A hs ht).trans ?_
    rw [← scaled hp,rate]
    field_simp
    exact hv.trans (le_mul_of_one_le_left (hj.trans hv) he)
  have hf := (FanMeter.bounds hl f (catalog C N) U).2.trans ha
  have hg := (FanMeter.bounds hl g (catalog C N) U).2.trans ha
  unfold potential charge
  linarith only [hx,hf,hg]

theorem reduce {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
      ∀ g T, Tiling (rows C N) (depth N) g A T →
      ∃ R ⊆ T, robust C N R ∧ Tiling (rows C N) (depth N) g A R ∧
        ((T \ R).card:ℝ) * volume C N ≤ charge C * scale N := by
  filter_upwards [cost hc,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht g T hT
  have hd : 0 ≤ rate N := div_nonneg (log_nonneg hn.2.1) (log_natCast_nonneg _)
  obtain ⟨R,hr,hh,he⟩ := prune hd Nat.minFac other (catalog C N) T hT.1
  have hR : Tiling (rows C N) (depth N) g A R :=
    ⟨fun _ hi _ hj => hT.1 (hr hi) (hr hj),fun b hb => hT.2 b (hr hb)⟩
  have hl : ((T \ R).card:ℝ) + R.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hr
  rw [TileVolume.count hT,TileVolume.count hR,Nat.cast_mul,Nat.cast_mul,← hl] at he
  exact ⟨R,hr,hh,hR,by linarith only [he,h D A hs ht _ hT.sub Nat.minFac other]⟩

end
end FanBudget
