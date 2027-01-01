import GoldbachSignalRemaining

/-!
# Orthogonality in a translate of the group of lifted characters
-/

namespace OrbitGroup
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TraceReflection SignalProject

variable {N m : ℕ} [NeZero N] [NeZero m]

def shift (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (χ : DirichletCharacter ℂ m) :=
  ξ * DirichletCharacter.changeLevel hd χ

def family (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) :=
  univ.image (shift hd ξ)

omit [NeZero m] in
theorem inj (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) :
    Function.Injective (shift hd ξ) :=
  fun _ _ h => DirichletCharacter.changeLevel_injective hd (mul_left_cancel h)

theorem size (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) :
    (family hd ξ).card = m.totient := by
  rw [family,card_image_of_injective _ (inj hd ξ),card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

omit [NeZero N] [NeZero m] in
theorem unit_value (hd : m ∣ N) (ξ : DirichletCharacter ℂ N)
    (χ : DirichletCharacter ℂ m) {x : ℕ} (hx : x.Coprime N) :
    shift hd ξ χ (x:ZMod N) = ξ (x:ZMod N) * χ (x:ZMod m) := by
  have he : DirichletCharacter.changeLevel hd χ (x:ZMod N) = χ (x:ZMod m) := by
    simpa using χ.changeLevel_eq_cast_of_dvd' hd (a:=(x:ℤ))
      (Nat.isCoprime_iff_coprime.mpr hx)
  rw [shift,MulChar.mul_apply,he]

def kernel (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (r x : ℕ) :=
  (∑ χ ∈ family hd ξ, χ (r:ZMod N)⁻¹ * χ (x:ZMod N)).re

theorem orthogonal (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) {r x : ℕ}
    (hr : r.Coprime N) (hx : x.Coprime N) :
    kernel hd ξ r x =
      if r ≡ x [MOD m] then m.totient * (ξ (r:ZMod N)⁻¹ * ξ (x:ZMod N)).re else 0 := by
  have hu := hr.coprime_dvd_right hd
  have h (χ : DirichletCharacter ℂ m) :
      shift hd ξ χ (r:ZMod N)⁻¹ * shift hd ξ χ (x:ZMod N) =
        (ξ (r:ZMod N)⁻¹ * ξ (x:ZMod N)) * (χ (r:ZMod m)⁻¹ * χ (x:ZMod m)) := by
    rw [← TraceReflection.inverse _ hr,unit_value hd ξ χ hr,unit_value hd ξ χ hx,
      map_mul,TraceReflection.inverse _ hr,TraceReflection.inverse _ hu]
    ring
  rw [kernel,family,sum_image (inj hd ξ).injOn]
  simp_rw [h]
  rw [← mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ
    ((ZMod.isUnit_iff_coprime r m).mpr hu)]
  simp only [ZMod.natCast_eq_natCast_iff]
  split <;> simp [mul_comm]

theorem diagonal (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) {x : ℕ}
    (hx : x.Coprime N) : kernel hd ξ x x = m.totient := by
  rw [orthogonal hd ξ hx hx,ite_eq_left (Nat.ModEq.refl _),← map_mul,
    (ZMod.inv_mul_eq_one_of_isUnit ((ZMod.isUnit_iff_coprime x N).mpr hx) _).mpr rfl,
    map_one,Complex.one_re,mul_one]

theorem bound (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) {r : ℕ} (hr : r.Coprime N) (x : ℕ) :
    |kernel hd ξ r x| ≤ if r ≡ x [MOD m] then (m.totient:ℝ) else 0 := by
  by_cases hx : x.Coprime N
  · rw [orthogonal hd ξ hr hx]
    split
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      apply mul_le_of_le_one_right (Nat.cast_nonneg _)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ξ.norm_le_one _)).trans (ξ.norm_le_one _)
    simp
  have h (χ : DirichletCharacter ℂ N) : χ (x:ZMod N) = 0 :=
    MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime x N).mp hx)
  simp [kernel,h]
  split <;> positivity

end
end OrbitGroup
