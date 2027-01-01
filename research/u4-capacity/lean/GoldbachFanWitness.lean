import GoldbachFanPacking

/-!
# Matching the leading coefficient when only principal tests are imposed
-/

namespace FanWitness
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool FanAvoid FanPacking FanPrime FanVolume TileBlock TileSize TilePrimes

def attained (C H : ℝ) (N : ℕ) : Prop :=
  ∃ T, full C N T ∧ H*W N ≤ T.card

theorem construction {C H : ℝ} (hc : 0 ≤ C) (hH : H < factor C) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ M : ℝ, ∀ᶠ N : ℕ in atTop,
      ((hits a N).card:ℝ) ≤ M*J N → attained C H N := by
  obtain ⟨d,hd,hd'⟩ := narrow (b:=factor C) (f:=fun x => H*x^2)
    (by fun_prop) (by simpa using hH)
  obtain ⟨b,hb,hb'⟩ := narrow (b:=d) (f:=fun x => x^3) (by fun_prop) (by simpa using hd.1)
  have hp := zero_lt_one.trans hb.1
  have hu := zero_lt_one.trans hd.1
  have hv : 0 < C+1 := by positivity
  have ha : 0 ≤ (C+1)/b := by positivity
  have hl : (C+1)/b < C+1 := div_lt_self hv hb.1
  have hs : 4*(C+1)/d < 4*((C+1)/b)/b^2 := by
    field_simp
    linarith only [hb']
  refine ⟨_,ha,fun M => ?_⟩
  filter_upwards [ProfileSquares.asymptotics,FanTable.from_below hc hd,
    FanPacking.lower hc ha hl hb (by positivity) hs M] with N hn hf ht
  intro hh
  obtain ⟨T,hT,he⟩ := ht hh
  rw [div_mul_eq_mul_div,div_le_iff₀ hu] at he
  have hw := (FanVolume.identity hc hn.1 hn.2.1 hn.2.2.1).2.1
  refine ⟨T,hT,le_of_mul_le_mul_right ?_ (by positivity : 0 < d^2)⟩
  linarith only [hf _ he,mul_le_mul_of_nonneg_right hd'.le hw.le]

end
end FanWitness
