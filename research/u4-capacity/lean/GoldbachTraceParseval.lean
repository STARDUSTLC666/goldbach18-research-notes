import GoldbachTraceReflection

/-!
# The unsigned second moment on the unit group
-/

namespace TraceParseval
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection

variable {N : ℕ} [NeZero N]

theorem squares (w : ℕ → ℝ) :
    ∑ χ : DirichletCharacter ℂ N, ‖coeff χ w‖^2 = N.totient * ∑ n ∈ points N, (w n)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have h (χ : DirichletCharacter ℂ N) :
      ((‖coeff χ w‖^2:ℝ):ℂ) =
        ∑ n ∈ points N, (χ (n:ZMod N)⁻¹ * coeff χ w) * (w n:ℂ) := by
    have hc : conj (coeff χ w) = ∑ n ∈ points N, conj (χ (n:ZMod N) * (w n:ℂ)) := by
      unfold coeff
      rw [map_sum]
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hc,mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [map_mul,Complex.conj_ofReal,TraceReflection.inverse χ (inside hn).2.2]
    ring
  simp_rw [h]
  rw [sum_comm,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul,evaluate hn,Complex.ofReal_pow]
  ring

theorem unsigned (w : ℕ → ℝ) :
    (∑ χ ∈ other N, ‖coeff χ w‖^2) + ‖coeff (1 : DirichletCharacter ℂ N) w‖^2 =
      N.totient * ∑ n ∈ points N, (w n)^2 := by
  rw [other,sum_erase_add _ _ (mem_univ 1),squares]

end
end TraceParseval
