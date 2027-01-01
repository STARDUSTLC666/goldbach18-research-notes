import GoldbachTileSpread

/-!
# Fourth moments at one modulus reduce to product congruences
-/

namespace TileFourth
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileSpread OrbitOdd

variable {p : ℕ}

theorem kernel (p : ℕ) [NeZero p] (a b : ℕ) :
    (∑ χ : DirichletCharacter ℂ p, (conj (χ (a:ZMod p)) * χ (b:ZMod p)).re) ≤
      (p:ℝ) * (if a ≡ b [MOD p] then 1 else 0) := by
  by_cases h : a.Coprime p
  · simp_rw [TraceReflection.inverse _ h]
    rw [← Complex.re_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ
      ((ZMod.isUnit_iff_coprime a p).mpr h)]
    simp only [ZMod.natCast_eq_natCast_iff]
    split
    · simpa using (Nat.cast_le (α:=ℝ)).mpr (Nat.totient_le p)
    · simp
  have he (χ : DirichletCharacter ℂ p) : χ (a:ZMod p) = 0 :=
    MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime a p).mp h)
  simp only [he,map_zero,zero_mul,Complex.zero_re,sum_const_zero]
  split <;> positivity

theorem square (χ : DirichletCharacter ℂ p) (X : Finset ℕ) :
    test χ X ^ 2 = ∑ u ∈ X ×ˢ X, χ (mul u:ZMod p) := by
  rw [sq,test,sum_mul_sum,sum_product]
  simp only [mul,Nat.cast_mul,map_mul]

theorem expand (χ : DirichletCharacter ℂ p) (X : Finset ℕ) :
    ‖test χ X‖^4 = ∑ u ∈ X ×ˢ X, ∑ v ∈ X ×ˢ X,
      (conj (χ (mul u:ZMod p)) * χ (mul v:ZMod p)).re := by
  have h : ‖test χ X‖^4 = (conj (test χ X ^ 2) * test χ X ^ 2).re := by
    rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,norm_pow]
    ring
  rw [h,square,map_sum,sum_mul_sum,Complex.re_sum]
  simp_rw [Complex.re_sum]

theorem bound (p : ℕ) [NeZero p] (X : Finset ℕ) :
    ∑ χ : DirichletCharacter ℂ p, ‖test χ X‖^4 ≤ (p:ℝ)*collisions p X := by
  simp_rw [expand]
  rw [sum_comm,collisions,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun v _ => kernel _ _ _

theorem split (x y : ℂ) : ‖x-y‖^4 ≤ 8*(‖x‖^4 + ‖y‖^4) := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 4)
  have h : (‖x‖ + ‖y‖)^2 ≤ 2*(‖x‖^2 + ‖y‖^2) := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  have he := pow_le_pow_left₀ (by positivity) h 2
  linarith only [he,sq_nonneg (‖x‖^2-‖y‖^2)]

theorem difference (p : ℕ) [NeZero p] (D A : Finset ℕ) :
    ∑ χ ∈ oddSet p, ‖test χ A - test χ D‖^4 ≤
      8*p*(collisions p A + collisions p D) := by
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun χ : DirichletCharacter ℂ p =>
      ‖test χ A - test χ D‖^4) (subset_univ (oddSet p)) (fun _ _ _ => by positivity)).trans
      (sum_le_sum fun χ _ => split (test χ A) (test χ D))
  rw [← mul_sum,sum_add_distrib] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (bound p A) (bound p D))
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))

end
end TileFourth
