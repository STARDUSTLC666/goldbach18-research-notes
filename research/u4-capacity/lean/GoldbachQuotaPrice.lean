import GoldbachShiftBound

/-!
# Reciprocal charges on two residue fibres
-/

namespace QuotaPrice
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes

/-- A fibre of zero size fails the test outright. -/
def price (G u : ℝ) : ℝ := if u ≤ 0 then 1 else min 1 (G / (2*u))

theorem range_price {G : ℝ} (hg : 0 ≤ G) (u : ℝ) :
    0 ≤ price G u ∧ price G u ≤ 1 := by
  unfold price
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · rename_i h
    have := lt_of_not_ge h
    exact ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem cap {G u : ℝ} (hg : 0 ≤ G) (hu : 0 ≤ u) : u * price G u ≤ G / 2 := by
  rcases hu.eq_or_lt with he|he
  · rw [← he,zero_mul]; positivity
  rw [price,ite_eq_right he.not_ge]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hu).trans_eq (by field_simp)

/-- The three positive terms have product one. -/
theorem triple {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (h : x*y*z = 1) :
    3 ≤ x+y+z := by
  have h₁ := Real.log_le_sub_one_of_pos hx
  have h₂ := Real.log_le_sub_one_of_pos hy
  have h₃ := Real.log_le_sub_one_of_pos hz
  have ht := congrArg Real.log h
  rw [Real.log_mul (by positivity) hz.ne',Real.log_mul hx.ne' hy.ne',Real.log_one] at ht
  linarith only [h₁,h₂,h₃,ht]

theorem charge {G u v e : ℝ} (hg : 0 < G) (he : 0 ≤ e) (h : u*v ≤ G^2 + e) :
    1 ≤ price G u + price G v + e / (2*G^2) := by
  have hu := (range_price hg.le u).1
  have hv := (range_price hg.le v).1
  have he' : 0 ≤ e / (2*G^2) := by positivity
  by_cases a : price G u = 1
  · linarith only [a,hv,he']
  by_cases b : price G v = 1
  · linarith only [b,hu,he']
  have aux (s : ℝ) (c : price G s ≠ 1) : 0 < s ∧ price G s = G/(2*s) := by
    have hp : 0 < s := lt_of_not_ge (fun he => c (by rw [price,ite_eq_left he]))
    rw [price,ite_eq_right hp.not_ge] at c ⊢
    exact ⟨hp,min_eq_right (le_of_not_ge fun h => c (min_eq_left h))⟩
  obtain ⟨hu',h₁⟩ := aux u a
  obtain ⟨hv',h₂⟩ := aux v b
  have hb := triple (x:=G/u) (y:=G/v) (z:=u*v/G^2)
    (by positivity) (by positivity) (by positivity) (by field_simp)
  have hc := div_le_div_of_nonneg_right h (sq_nonneg G)
  rw [add_div,div_self (by positivity)] at hc
  rw [h₁,h₂,show G/(2*u)=G/u/2 by ring,show G/(2*v)=G/v/2 by ring,
    show e/(2*G^2)=e/G^2/2 by ring]
  linarith only [hb,hc]

end
end QuotaPrice
