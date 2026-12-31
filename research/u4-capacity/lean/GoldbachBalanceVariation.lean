import GoldbachBalanceTail

/-!
# Total variation measured by shortfall on the nonzero classes
-/

namespace BalanceVariation
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BalanceLocal
open ProductScarce (size)

def shortfall (x y : ℝ) := max (y-x) 0

def variation (U : Finset ℕ) (p : ℕ) :=
  ∑ r ∈ units p, shortfall (observed U p r) (target p)

theorem point {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    t * shortfall x y ≤ BalanceLocal.dist x y + t^2 * y / 2 := by
  have hp : 0 < x+y := by positivity
  rw [shortfall,BalanceLocal.dist]
  rcases le_total x y with hh|hh
  · rw [max_eq_left (sub_nonneg.mpr hh)]
    have h₁ : (x-y)^2/(2*y) ≤ (x-y)^2/(x+y) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp (by linarith)
    refine le_trans ?_ (add_le_add h₁ le_rfl)
    rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (y-x-t*y)]
  rw [max_eq_right (sub_nonpos.mpr hh),mul_zero]
  positivity

theorem target_sum {p : ℕ} (hp : p.Prime) :
    ∑ _ ∈ units p, target p = 1 := by
  rw [sum_const,nsmul_eq_mul,BalanceLocal.count hp,target,mul_inv_cancel₀ (gt hp).ne']

theorem bound {p : ℕ} (hp : p.Prime) (U : Finset ℕ) :
    variation U p ^ 2 ≤ 2 * BalanceLocal.energy U p := by
  have h := sum_le_sum (s:=units p) fun r _ =>
    point (t:=variation U p) (nn U p r) (target_pos hp)
  rw [← mul_sum,sum_add_distrib,← sum_div,← mul_sum,target_sum hp] at h
  unfold variation at *
  unfold BalanceLocal.energy
  linarith only [h]

theorem scaled (U : Finset ℕ) (p : ℕ) :
    U.card * variation U p =
      ∑ r ∈ units p, max (U.card * target p - size U (p,r)) 0 := by
  rw [variation,mul_sum]
  apply sum_congr rfl
  intro r _
  rcases eq_empty_or_nonempty U with he|he
  · simp [he,size,FreeCoverage.row]
  rw [shortfall,mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero,mul_sub,observed,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (card_pos.mpr he)).ne']

theorem monotone {T U : Finset ℕ} (hi : T ⊆ U) {p : ℕ} (hp : p.Prime) :
    U.card * variation U p ≤ U.card * variation T p + (U.card - (T.card:ℝ)) := by
  have hh : (T.card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card hi)
  have h₀ : 0 ≤ variation T p := sum_nonneg fun _ _ => le_max_right _ _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hh h₀) le_rfl)
  rw [scaled,scaled]
  have h₁ : (U.card:ℝ)-T.card = ∑ _ ∈ units p, ((U.card:ℝ)-T.card) * target p := by
    rw [← mul_sum,target_sum hp,mul_one]
  rw [h₁,← sum_add_distrib]
  refine sum_le_sum fun r _ => max_le ?_ ?_
  · have h₂ : size T (p,r) ≤ size U (p,r) :=
      Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))
    linarith only [h₂,le_max_left (T.card * target p - size T (p,r)) 0]
  exact add_nonneg (le_max_right _ _) (mul_nonneg (sub_nonneg.mpr hh) (target_pos hp).le)

end
end BalanceVariation
