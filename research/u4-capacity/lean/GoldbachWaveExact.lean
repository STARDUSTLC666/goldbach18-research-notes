import GoldbachWaveClean

/-!
# Exact orthogonality of the retained columns at all small dyadic powers
-/

namespace WaveExact
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WavePrune OrbitOdd TraceReflection

variable {q H : ℕ} [NeZero q] {S : Finset ℕ}

def mass (S : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
  2*‖OrbitPhase.coef a χ S‖^2

def mainTerm (q : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :=
  (q.totient:ℝ) * ∑ x ∈ S, ‖a x‖^2

theorem basis (h : Clean q H S) {x y j : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hj : j ≤ H) :
    OrbitOdd.kernel q y (2^j*x) = if j=0 ∧ y=x then (q.totient:ℂ) else 0 := by
  obtain ⟨h₁,h₂⟩ := h.2 x hx y hy
  rw [OrbitOdd.formula (h.1 _ hy)]
  by_cases he : j=0
  · have hu : ¬q ∣ y+x := fun hd => h₁ (Or.inr hd)
    rw [he,pow_zero,one_mul,ite_eq_right hu,sub_zero]
    by_cases hv : y=x
    · subst y
      simp [Nat.ModEq.refl]
    have hw : ¬y ≡ x [MOD q] := fun hd => h₁ (Or.inl ⟨hv,hd⟩)
    simp [hv,hw]
  obtain ⟨ha,hb⟩ := h₂ j (mem_Icc.mpr ⟨Nat.pos_of_ne_zero he,hj⟩)
  have hv : ¬y ≡ 2^j*x [MOD q] := fun hd => ha hd.symm
  rw [add_comm y,ite_eq_right hv,ite_eq_right hb,sub_zero,ite_eq_right (fun h => he h.1)]

theorem expansion (h : Clean q H S) (a : ℕ → ℂ) (m : ℕ) (χ : DirichletCharacter ℂ q) :
    χ (m:ZMod q)*(mass S a χ:ℂ) =
      2 * ∑ x ∈ S, ∑ y ∈ S, (conj (a y)*a x)*(χ (y:ZMod q)⁻¹ * χ ((m*x:ℕ):ZMod q)) := by
  rw [mass,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,← Complex.conj_mul',
    OrbitPhase.coef,map_sum,mul_sum,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_mul,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [map_mul,TraceReflection.inverse _ (h.1 _ hy),Nat.cast_mul,map_mul]
  ring

theorem vanish (h : Clean q H S) (a : ℕ → ℂ) {j : ℕ} (hj : j ≤ H) :
    ∑ χ ∈ oddSet q, χ (2:ZMod q)^j*(mass S a χ:ℂ) =
      if j=0 then (mainTerm q S a:ℂ) else 0 := by
  have he (χ : DirichletCharacter ℂ q) : χ (2:ZMod q)^j = χ ((2^j:ℕ):ZMod q) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,map_pow]
  simp_rw [he,expansion h a,← mul_sum]
  rw [sum_comm,mul_sum]
  have hi (x : ℕ) (hx : x ∈ S) :
      2 * (∑ χ ∈ oddSet q, ∑ y ∈ S, (conj (a y)*a x) *
        (χ (y:ZMod q)⁻¹ * χ ((2^j*x:ℕ):ZMod q))) =
      if j=0 then (q.totient:ℂ)*(‖a x‖:ℂ)^2 else 0 := by
    rw [sum_comm,mul_sum]
    have hs (y : ℕ) (hy : y ∈ S) := basis h hx hy hj
    refine Eq.trans (b:=∑ y ∈ S, (conj (a y)*a x)*OrbitOdd.kernel q y (2^j*x))
      (sum_congr rfl fun y _ => ?_) ?_
    · rw [← mul_sum,OrbitOdd.kernel,mul_left_comm]
    rw [sum_congr rfl (fun y hy => congrArg (fun v => (conj (a y)*a x)*v) (hs y hy))]
    by_cases h₀ : j=0
    · simp [h₀,hx,Complex.mul_conj',mul_comm]
    simp [h₀]
  rw [sum_congr rfl hi]
  by_cases h₀ : j=0 <;> simp [h₀,mainTerm,mul_sum]

end
end WaveExact
