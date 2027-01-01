import GoldbachFanAvoid

/-!
# A full tiling after removing every sparse table
-/

namespace FanPacking
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool FanSupply FanAvoid FanBudget FanFactor TileBlock TilePartition TileSize TilePrimes

def full (C : ℝ) (N : ℕ) (T : Finset Table) : Prop :=
  robust C N T ∧ Tiling (rows C N) (depth N) (fun _ => 0) (cover T) T ∧
    ∃ D, Shape N D (cover T) ∧ Principal C N D (cover T)

theorem shrink {r : ℕ} {s : ℝ} {g : ℕ → ℕ} {U : Finset ℕ} {T : Finset Table}
    (ht : Tiling r s g U T) : Tiling r s g (cover T) T := by
  refine ⟨ht.1,fun b hb => ?_⟩
  obtain ⟨⟨h₁,h₂,h₃,_⟩,h₄⟩ := ht.2 b hb
  exact ⟨⟨h₁,h₂,h₃,fun _ he => mem_biUnion.mpr ⟨b,hb,he⟩⟩,h₄⟩

theorem pack {a C : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hb : a < C+1) :
    ∀ᶠ N : ℕ in atTop, ∀ z : ℝ, ((hits a N).card:ℝ) ≤ z →
      z + (charge C + 3)*J N ≤ (clean a N).card →
      ∃ T, full C N T ∧ z ≤ (T.card:ℝ)*volume C N := by
  filter_upwards [TileRange.eventual hc,supply ha,errors,FanRange.passes hc ha hb,
    FanBudget.reduce hc] with N hg hs he hp hr
  intro z hh hz
  have hpos : 0 ≤ charge C := by unfold charge;positivity
  have hj : 0 < J N := zero_lt_one.trans_le he.1
  have hu : (hits a N).card ≤ (clean a N).card := Nat.cast_le (α:=ℝ) |>.mp
    (hh.trans ((le_add_of_nonneg_right (by positivity)).trans hz))
  obtain ⟨D,hd⟩ := realize (Subset.refl _) hu hs.1
  have hh' := hp _ _ hd sub
  obtain ⟨T,hT,hl⟩ := TileGreedy.pack (g:=fun _ => 0) (J:={0}) hg (clean a N)
    (sub.trans (FanSupply.compare hb hg.1)) (by simp)
  rw [card_singleton,Nat.cast_one,one_mul] at hl
  obtain ⟨R,hR,hd',ht,hk⟩ := hr _ _ hd hh'.pass _ _ hT
  have ht' : ((clean a N \ cover T).card:ℝ) + (cover T).card = (clean a N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hT.sub
  rw [TileVolume.count hT,← card_sdiff_add_card_eq_card hR,Nat.cast_mul,Nat.cast_add] at ht'
  have hv : z ≤ (R.card:ℝ)*volume C N := by
    linarith only [ht',hz,hk,hl,he.2.1,mul_le_mul_of_nonneg_left he.2.2 hpos]
  have hu' : (hits a N).card ≤ (cover R).card := by
    rw [TileVolume.count ht]
    exact_mod_cast hh.trans hv
  obtain ⟨D',hd''⟩ := realize ht.sub hu' hs.1
  exact ⟨R,⟨hd',shrink ht,D',hd'',hp _ _ hd'' (ht.sub.trans sub)⟩,hv⟩

theorem lower {C a b H : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hb : a < C+1)
    (hs : FanPrime.slack b) (hH : 0 < H) (hm : H < 4*a/b^2) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ((hits a N).card:ℝ) ≤ M*J N →
      ∃ T, full C N T ∧ H*V N ≤ (T.card:ℝ)*volume C N := by
  filter_upwards [FanStock.lower ha hs,pack hc ha hb,errors,absorb hH M,
    absorb hm (M+charge C+36)] with N ht hp he h₁ h₂
  intro hh
  rw [zero_mul,zero_add] at h₁
  exact hp _ (hh.trans h₁) (by linarith only [FanAvoid.cost a N,ht,he.1,h₂,hh])

end
end FanPacking
