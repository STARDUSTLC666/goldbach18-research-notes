import GoldbachFanVolume

/-!
# The improved uniform coefficient at the unchanged dimensions of version 30
-/

namespace FanTable
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanVolume FanPrime FanGlobal TileBlock TilePartition TileSize TilePrimes

theorem from_above {C b : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, (t:ℝ)*volume C N ≤ 4*(C+1)*b*V N →
      (t:ℝ) ≤ factor C * b^2 * W N := by
  have hp := zero_lt_one.trans hb.1
  filter_upwards [ProfileSquares.asymptotics,rounded hc hb] with N hn hr
  obtain ⟨hu,_,he⟩ := identity hc hn.1 hn.2.1 hn.2.2.1
  intro t ht
  apply le_of_mul_le_mul_right _ hu
  rw [← he] at ht
  unfold factor
  linarith only [mul_le_mul_of_nonneg_left hr.1 (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left ht hp.le]

theorem from_below {C b : ℝ} (hc : 0 ≤ C) (hb : slack b) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, 4*(C+1)*V N ≤ (t:ℝ)*volume C N*b →
      factor C * W N ≤ (t:ℝ)*b^2 := by
  have hp := zero_lt_one.trans hb.1
  filter_upwards [ProfileSquares.asymptotics,rounded hc hb] with N hn hr
  obtain ⟨hu,_,he⟩ := identity hc hn.1 hn.2.1 hn.2.2.1
  intro t ht
  apply le_of_mul_le_mul_right _ hu
  rw [← he] at ht
  unfold factor
  linarith only [ht,mul_le_mul_of_nonneg_left hr.2
    (by positivity : 0 ≤ (t:ℝ)*b)]

theorem sharp {C H : ℝ} (hc : 0 ≤ C) (hh : factor C < H) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Pass C N D A →
      ∀ g T, Tiling (rows C N) (depth N) g A T →
        (T.card:ℝ) ≤ H*W N := by
  obtain ⟨b,hb,h⟩ := narrow (f:=fun b => factor C * b^2) (b:=H)
    (by fun_prop) (by simpa using hh)
  have hu : 4*(C+1) < 4*(C+1)*b := lt_mul_of_one_lt_right (by positivity) hb.1
  filter_upwards [FanGlobal.sharp hc hu,from_above hc hb, ProfileSquares.asymptotics]
    with N hk ht hn
  intro D A hs hp g T hT
  obtain ⟨hd,he⟩ := hk D A hs hp _ hT.sub
  rw [TileVolume.count hT,Nat.cast_mul] at he
  have hw := (identity hc hn.1 hn.2.1 hn.2.2.1).2.1
  exact (ht T.card (by linarith only [hd,he])).trans (mul_le_mul_of_nonneg_right h.le hw.le)

theorem all_tests {C H : ℝ} (hc : 0 ≤ C) (hh : factor C < H) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ g T, Tiling (rows C N) (depth N) g A T →
        (T.card:ℝ) ≤ H*W N := by
  filter_upwards [sharp hc hh] with N h
  exact fun D A hs ht => h D A hs (pass ht)

end
end FanTable
