import GoldbachArcSize

/-!
# A discrete Fourier transform for rotations of a sector
-/

namespace WaveFourier
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ZMod

variable {n : ℕ} [NeZero n]

theorem modulus (t : ZMod n) : ‖stdAddChar t‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

theorem negative (t : ZMod n) : stdAddChar (-t) = conj (stdAddChar t) := by
  have h : stdAddChar t ≠ 0 := norm_ne_zero_iff.mp (by rw [modulus];norm_num)
  apply mul_right_cancel₀ h
  rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one,
    ArcKernel.unit (modulus t)]

theorem orthogonal (i : ZMod n) :
    ∑ k : ZMod n, stdAddChar (i*k) = if i=0 then (n:ℂ) else 0 := by
  split
  next hi => simp [hi,AddChar.map_zero_eq_one,ZMod.card]
  next hi => exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n hi)

def ft (f : ZMod n → ℂ) (k : ZMod n) := ∑ t, stdAddChar (t*k)*f t

theorem inner (f g : ZMod n → ℂ) :
    ∑ k, conj (ft f k) * ft g k = (n:ℂ) * ∑ t, conj (f t) * g t := by
  have he (k : ZMod n) :
      conj (ft f k) * ft g k =
        ∑ t, ∑ s, stdAddChar ((s-t)*k) * (conj (f t) * g s) := by
    rw [ft,ft,map_sum,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul,← negative,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul,orthogonal,sub_eq_zero,ite_mul,zero_mul]
  simp

theorem plancherel (f : ZMod n → ℂ) :
    ∑ k, ‖ft f k‖^2 = (n:ℝ) * ∑ t, ‖f t‖^2 := by
  have h := inner f f
  simp_rw [Complex.conj_mul'] at h
  exact_mod_cast h

def shift (f : ZMod n → ℂ) (s t : ZMod n) := f (t-s) - f t

theorem translate (f : ZMod n → ℂ) (s k : ZMod n) :
    ft (shift f s) k = (stdAddChar (s*k)-1)*ft f k := by
  simp only [ft,shift,mul_sub,sum_sub_distrib,sub_mul,one_mul]
  rw [mul_sum]
  refine congrArg (fun x : ℂ => x - _) ?_
  refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun t => ?_
  change stdAddChar (t*k)*f (t-s) = stdAddChar (s*k)*(stdAddChar ((t-s)*k)*f (t-s))
  rw [← mul_assoc,← AddChar.map_add_eq_mul,← add_mul,add_sub_cancel]

end
end WaveFourier
