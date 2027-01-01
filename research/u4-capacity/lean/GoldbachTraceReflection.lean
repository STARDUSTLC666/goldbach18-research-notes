import GoldbachCertificates

/-!
# An exact multiplicative Fourier formula for reflection about N/2
-/

namespace TraceReflection
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic ArithmeticFunction
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

variable {N : ℕ}

def points (N : ℕ) := (Icc 1 (N-1)).filter fun n => n.Coprime N

def coeff (χ : DirichletCharacter ℂ N) (w : ℕ → ℝ) : ℂ :=
  ∑ n ∈ points N, χ (n : ZMod N) * (w n:ℂ)

def reflected (N : ℕ) (w : ℕ → ℝ) :=
  ∑ n ∈ points N, w n * w (N-n)

theorem inside {n : ℕ} (hn : n ∈ points N) : 1 ≤ n ∧ n < N ∧ n.Coprime N := by
  obtain ⟨ha,hc⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  exact ⟨h₁,by omega,hc⟩

theorem reflect {n : ℕ} (hn : n ∈ points N) : N-n ∈ points N := by
  obtain ⟨h₁,h₂,hc⟩ := inside hn
  have h : (N-n).Coprime N := by
    rw [← Nat.coprime_sub_self_right (show N-n ≤ N by omega),Nat.sub_sub_self h₂.le]
    exact (Nat.coprime_sub_self_left h₂.le).mpr hc.symm
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩

theorem inverse [NeZero N] (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : n.Coprime N) :
    conj (χ (n : ZMod N)) = χ (n : ZMod N)⁻¹ := by
  have hh : χ (n : ZMod N) * χ (n : ZMod N)⁻¹ = 1 := by
    rw [← map_mul,ZMod.coe_mul_inv_eq_one _ hn,map_one]
  change star (χ _) = _
  rw [MulChar.star_apply',MulChar.inv_apply_eq_inv']
  exact inv_eq_of_mul_eq_one_right hh

theorem flip [NeZero N] (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : n ∈ points N) :
    χ (-1) * conj (χ (n : ZMod N)) = χ ((↑(N-n) : ZMod N)⁻¹) := by
  have he : (↑(N-n) : ZMod N) = -(n : ZMod N) := by
    rw [Nat.cast_sub (inside hn).2.1.le,ZMod.natCast_self,zero_sub]
  rw [← inverse χ (inside (reflect hn)).2.2,he]
  rcases χ.even_or_odd with h|h
  · rw [h.eval_neg χ (n:ZMod N),show χ (-1) = 1 from h,one_mul]
  rw [h.eval_neg χ (n:ZMod N),show χ (-1) = -1 from h,neg_one_mul,map_neg]

theorem evaluate [NeZero N] {r : ℕ} (hr : r ∈ points N) (w : ℕ → ℝ) :
    ∑ χ : DirichletCharacter ℂ N, χ (r : ZMod N)⁻¹ * coeff χ w =
      (N.totient:ℂ) * (w r:ℂ) := by
  unfold coeff
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  have h (n : ℕ) (hn : n ∈ points N) :
      (∑ χ : DirichletCharacter ℂ N, χ (r : ZMod N)⁻¹ * χ (n : ZMod N)) =
        if r=n then (N.totient:ℂ) else 0 := by
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ
      ((ZMod.isUnit_iff_coprime r N).mpr (inside hr).2.2)]
    simp only [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt (inside hr).2.1,
      Nat.mod_eq_of_lt (inside hn).2.1]
  simp_rw [← sum_mul]
  rw [sum_congr rfl (fun n hn => congrArg (fun a : ℂ => a * (w n:ℂ)) (h n hn))]
  simp [ite_mul,hr]

def signed (χ : DirichletCharacter ℂ N) (w : ℕ → ℝ) : ℝ :=
  if χ.Odd then ‖coeff χ w‖^2 else -(‖coeff χ w‖^2)

theorem signed_eq (χ : DirichletCharacter ℂ N) (w : ℕ → ℝ) :
    (-(signed χ w):ℂ) = χ (-1) * (coeff χ w * conj (coeff χ w)) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rcases χ.even_or_odd with h|h
  · rw [signed,ite_eq_right h.not_odd,show χ (-1) = 1 from h]
    push_cast
    ring
  rw [signed,ite_eq_left h,show χ (-1) = -1 from h]
  push_cast
  ring

theorem formula [NeZero N] (w : ℕ → ℝ) :
    -∑ χ : DirichletCharacter ℂ N, signed χ w = N.totient * reflected N w := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg,Complex.ofReal_sum,← sum_neg_distrib]
  simp_rw [signed_eq]
  have h (χ : DirichletCharacter ℂ N) :
      χ (-1) * (coeff χ w * conj (coeff χ w)) =
        ∑ n ∈ points N, (χ (↑(N-n) : ZMod N)⁻¹ * coeff χ w) * (w n:ℂ) := by
    have hc : conj (coeff χ w) = ∑ n ∈ points N, conj (χ (n:ZMod N) * (w n:ℂ)) := by
      unfold coeff
      rw [map_sum]
    rw [hc,mul_sum,mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [map_mul,Complex.conj_ofReal,← flip χ hn]
    ring
  simp_rw [h]
  rw [sum_comm,reflected,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul,evaluate (reflect hn),Complex.ofReal_mul]
  ring

def other (N : ℕ) [NeZero N] := (univ : Finset (DirichletCharacter ℂ N)).erase 1

theorem parity [NeZero N] (w : ℕ → ℝ) :
    (∑ χ ∈ other N, signed χ w) + N.totient * reflected N w =
      ‖coeff (1 : DirichletCharacter ℂ N) w‖^2 := by
  have h := formula (N:=N) w
  rw [← add_sum_erase _ _ (mem_univ 1)] at h
  have he := DirichletCharacter.even_one (S:=ℂ) (m:=N)
  rw [signed,ite_eq_right he.not_odd] at h
  unfold other
  linarith only [h]

end
end TraceReflection
