import GoldbachOrbitCount

/-!
# Odd characters of an auxiliary modulus isolate a signed pair of residue classes
-/

namespace OrbitOdd
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSplit OrbitCount TraceReflection
variable {q : ℕ} [NeZero q]

def oddSet (q : ℕ) [NeZero q] := univ.filter fun χ : DirichletCharacter ℂ q => χ.Odd

theorem primitive (hq : q.Prime) {χ : DirichletCharacter ℂ q} (h : χ ∈ oddSet q) :
    χ.conductor = q := by
  rcases (Nat.dvd_prime hq).mp χ.conductor_dvd_level with h₁|h₁
  · have he := χ.eq_one_iff_conductor_eq_one.mpr h₁
    subst χ
    have he : (1 : DirichletCharacter ℂ q).Odd := (mem_filter.mp h).2
    exact False.elim (DirichletCharacter.not_even_and_odd (1 : DirichletCharacter ℂ q)
      ⟨DirichletCharacter.even_one,he⟩)
  exact h₁

def kernel (q : ℕ) [NeZero q] (p x : ℕ) :=
  2 * ∑ χ ∈ oddSet q, χ (p:ZMod q)⁻¹ * χ (x:ZMod q)

theorem formula {p : ℕ} (hp : p.Coprime q) (x : ℕ) :
    kernel q p x = (if p ≡ x [MOD q] then (q.totient:ℂ) else 0) -
      (if q ∣ p+x then (q.totient:ℂ) else 0) := by
  have he (χ : DirichletCharacter ℂ q) :
      2 * (if χ.Odd then χ (p:ZMod q)⁻¹ * χ (x:ZMod q) else 0) =
        χ (p:ZMod q)⁻¹ * χ (x:ZMod q) - χ (p:ZMod q)⁻¹ * χ (-(x:ZMod q)) := by
    rw [← neg_one_mul (x:ZMod q),map_mul]
    rcases χ.even_or_odd with h|h
    · rw [ite_eq_right h.not_odd,show χ (-1) = 1 from h]
      ring
    rw [ite_eq_left h,show χ (-1) = -1 from h]
    ring
  have hu := (ZMod.isUnit_iff_coprime p q).mpr hp
  have hh : (p:ZMod q) = -(x:ZMod q) ↔ q ∣ p+x := by
    rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
  rw [kernel,oddSet,sum_filter,mul_sum]
  simp_rw [he]
  rw [sum_sub_distrib,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  simp only [ZMod.natCast_eq_natCast_iff,hh]

def entry (q : ℕ) [NeZero q] (w : ℕ → ℂ) (p x : ℕ) :=
  (conj (w p) * w x * kernel q p x).re

theorem single {p : ℕ} (hp : p.Coprime q) {w : ℕ → ℂ} (hw : ∀ x, ‖w x‖ = 1) (x : ℕ) :
    |entry q w p x - (if p=x then (q.totient:ℝ) else 0)| ≤
      (if clash q p x then (q.totient:ℝ) else 0) := by
  have hn : |(conj (w p) * w x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,RCLike.norm_conj,hw,hw,one_mul])
  have ht : |(conj (w p) * w x * q.totient).re| ≤ (q.totient:ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) q.totient)
  rw [entry,formula hp,clash]
  by_cases he : p=x
  · subst x
    have hc : conj (w p) * w p = 1 := by
      rw [Complex.conj_mul',hw]
      norm_num
    by_cases hd : q ∣ p+p <;> simp [hc,hd,Nat.ModEq.refl]
  by_cases h₁ : p ≡ x [MOD q] <;> by_cases h₂ : q ∣ p+x <;>
    simp [he,h₁,h₂] <;> simpa using ht

end
end OrbitOdd
