import GoldbachArcCount

/-!
# Odd-character bilinear correlations count signed dilated pairs
-/

namespace ArcFourier
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcMatch OrbitPhase TraceReflection OrbitOdd

def bilinear (q m : ℕ) [NeZero q] (X U : Finset ℕ) : ℂ :=
  2 * ∑ χ ∈ oddSet q, χ (m:ZMod q) * (conj (test χ U) * test χ X)

theorem expand {q : ℕ} [NeZero q] (m : ℕ) (X U : Finset ℕ)
    (χ : DirichletCharacter ℂ q) :
    χ (m:ZMod q) * (conj (test χ U) * test χ X) = ∑ z ∈ X ×ˢ eligible U q,
      χ (z.2:ZMod q)⁻¹ * χ ((m*z.1:ℕ):ZMod q) := by
  have hh : test χ (eligible U q) = test χ U := by
    simpa [coef,test] using OrbitPhase.restrict U (fun _ => 1) χ
  rw [← hh,test,test,map_sum,mul_sum,mul_sum,sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [TraceReflection.inverse _ (mem_filter.mp hy).2,Nat.cast_mul,map_mul]
  ring

theorem orthogonal (q m : ℕ) [NeZero q] (X U : Finset ℕ) :
    bilinear q m X U = (pairs m q X (eligible U q) false).card * (q.totient:ℂ) -
      (pairs m q X (eligible U q) true).card * (q.totient:ℂ) := by
  rw [bilinear]
  simp_rw [expand]
  rw [sum_comm,mul_sum]
  have he (z : ℕ × ℕ) (hz : z ∈ X ×ˢ eligible U q) :
      kernel q z.2 (m*z.1) =
        (if relation false m q z.1 z.2 then (q.totient:ℂ) else 0) -
        (if relation true m q z.1 z.2 then (q.totient:ℂ) else 0) := by
    have hp := (mem_filter.mp (mem_product.mp hz).2).2
    rw [formula hp]
    simp only [relation,ite_true,Bool.false_eq_true,ite_false,add_comm z.2,
      show z.2 ≡ m*z.1 [MOD q] ↔ m*z.1 ≡ z.2 [MOD q] from ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩]
  change (∑ z ∈ X ×ˢ eligible U q, kernel q z.2 (m*z.1)) = _
  rw [sum_congr rfl he,sum_sub_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul]
  rfl

theorem bound (q m : ℕ) [NeZero q] (X U : Finset ℕ) :
    ‖bilinear q m X U‖ ≤ (q.totient:ℝ) * (pairs m q X U false).card +
      (q.totient:ℝ) * (pairs m q X U true).card := by
  have hh (d : Bool) : ‖(pairs m q X (eligible U q) d).card * (q.totient:ℂ)‖ ≤
      (q.totient:ℝ) * (pairs m q X U d).card := by
    rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast,mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
    intro z hz
    obtain ⟨hp,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,(mem_filter.mp hy).1⟩,he⟩
  rw [orthogonal]
  exact (norm_sub_le _ _).trans (add_le_add (hh false) (hh true))

end
end ArcFourier
