import GoldbachTraceParseval

/-!
# Recover the signed change at a unit and at its reflection from either parity
-/

namespace SignalProject
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection
variable {N : ℕ} [NeZero N]

def mark (S : Finset ℕ) (x : ℕ) : ℝ := if x ∈ S then 1 else 0
def changeAt (D A : Finset ℕ) (x : ℕ) := mark D x - mark A x
def wave (D A : Finset ℕ) (χ : DirichletCharacter ℂ N) := test χ D - test χ A
def sample (D A : Finset ℕ) (x : ℕ) (χ : DirichletCharacter ℂ N) :=
  (χ (x:ZMod N)⁻¹ * wave D A χ).re

def mode (b : Bool) (χ : DirichletCharacter ℂ N) : Prop :=
  if b then χ.Odd else χ.Even

def sign (b : Bool) : ℝ := if b then -1 else 1

omit [NeZero N] in
theorem read (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n ∧ n < N) (χ : DirichletCharacter ℂ N) :
    coeff χ (mark S) = test χ S := by
  unfold coeff mark test
  simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  refine sum_subset inter_subset_left (fun n hn ho => ?_)
  apply MulChar.map_nonunit
  intro hu
  obtain ⟨h₁,h₂⟩ := hs n hn
  exact ho (mem_inter.mpr ⟨hn,mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,
    (ZMod.isUnit_iff_coprime n N).mp hu⟩⟩)

theorem ordinary {D A : Finset ℕ} (hs : Shape N D A) {x : ℕ} (hx : x ∈ points N) :
    ∑ χ : DirichletCharacter ℂ N, sample D A x χ = N.totient * changeAt D A x := by
  have h (S : Finset ℕ) (hu : ∀ n ∈ S, 0 < n ∧ n < N) :
      ∑ χ : DirichletCharacter ℂ N, χ (x:ZMod N)⁻¹ * test χ S =
        N.totient * (mark S x:ℂ) := by
    simp_rw [← read S hu]
    exact evaluate hx _
  have hd := h D fun n hn => ⟨(hs.1 n hn).1.pos,(hs.1 n hn).2⟩
  have ha := h A fun n hn => ⟨lt_of_lt_of_le (by decide) (hs.2.1 n hn).1,(hs.2.1 n hn).2.1⟩
  unfold sample wave changeAt
  rw [← Complex.re_sum]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,hd,ha,← mul_sub,← Complex.ofReal_sub,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_sub]

theorem combine (b : Bool) (D A : Finset ℕ) {x : ℕ} (hx : x ∈ points N)
    (χ : DirichletCharacter ℂ N) :
    2 * (if mode b χ then sample D A x χ else 0) =
      sample D A x χ + sign b * sample D A (N-x) χ := by
  unfold sample
  rw [← flip χ hx,TraceReflection.inverse χ (inside hx).2.2]
  rcases χ.even_or_odd with h|h
  · rw [show χ (-1) = 1 from h,one_mul]
    cases b <;> simp [mode,sign,h,h.not_odd]
    ring
  rw [show χ (-1) = -1 from h,neg_one_mul,neg_mul,Complex.neg_re]
  cases b <;> simp [mode,sign,h,h.not_even]
  ring

theorem projection {D A : Finset ℕ} (hs : Shape N D A) {x : ℕ}
    (hx : x ∈ points N) (b : Bool) :
    2 * ∑ χ ∈ univ.filter (mode (N:=N) b), sample D A x χ =
      N.totient * (changeAt D A x + sign b * changeAt D A (N-x)) := by
  rw [sum_filter,mul_sum]
  simp_rw [combine b D A hx]
  rw [sum_add_distrib,← mul_sum,ordinary hs hx,ordinary hs (reflect hx)]
  ring

end
end SignalProject
