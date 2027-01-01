import GoldbachArcLedger

/-!
# Summing the signed offsets uniformly in the dilation
-/

namespace ArcRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcRow ArcRoots ArcLedger OrbitCount OrbitEuler OrbitSieve
  ClassParameters FreeSieve FreeMain MaskCapacity ProfileDivisors

theorem main_term {C : ℝ} (hc : 0 ≤ C) {N m q : ℕ}
    (hl : 1 ≤ log N) (hm : 1 ≤ m) (hq : 1 ≤ q) :
    2*coeff C*base N/(m:ℝ) * ((q.totient:ℝ) * ∑ k ∈ steps q (m*N), P (k*q)) ≤
      24*coeff C*(N:ℝ)*base N := by
  have hx := base_nonneg hl
  have hc' := coeff_pos hc
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine (mul_le_mul_of_nonneg_left (budget (N:=m*N) hq)
    (by positivity : (0:ℝ) ≤ 2*coeff C*base N/m)).trans_eq ?_
  push_cast
  field_simp
  ring

theorem errors {C : ℝ} {N m q : ℕ} {U : Finset ℕ} {e : ℕ → ℝ}
    (hl : 1 ≤ log N) (hn : (N:ℝ)/(log N)^4 ≤ base N)
    (hm : 1 ≤ m) (hq' : q ≤ N) (hu : m.Coprime q)
    (hw : envelope C N m U e) (s : Bool) :
    (q.totient:ℝ) * (∑ k ∈ steps q (m*N), e (res m (offset s q k))) ≤
      3*N*(11*base N) := by
  have he : loss N ≤ 11*base N := by
    rw [loss,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hn (by norm_num)
  have hx := base_nonneg hl
  have hh := (sum_errors (H:=2*(m*N)/q) hm hu s hw.1).trans
    (mul_le_mul_of_nonneg_left (hw.2.1.trans he) (by positivity))
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) q.totient)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (multiplicity hm hq') (by positivity)

theorem add {C : ℝ} (hc : 0 ≤ C) {N m q : ℕ} {X U : Finset ℕ} {e : ℕ → ℝ}
    (hl : 1 ≤ log N) (hn : (N:ℝ)/(log N)^4 ≤ base N)
    (hm : 1 ≤ m) (hp : ∃ j : ℕ, m = 2^j)
    (hq : 1 ≤ q) (hq' : q ≤ N) (hu : m.Coprime q)
    (hx : ∀ x ∈ X, rough N x) (hr : ∀ x ∈ U, rough N x) (hw : envelope C N m U e) (d s : Bool) :
    (q.totient:ℝ) * ∑ k ∈ steps q (m*N), ((row m X U d (offset s q k)).card:ℝ) ≤
      2*kappa C * (N:ℝ) * base N := by
  have ha : (∑ k ∈ steps q (m*N), ((row m X U d (offset s q k)).card:ℝ)) ≤
      ∑ k ∈ steps q (m*N), ((2*coeff C*base N/m)*P (k*q) + e (res m (offset s q k))) := by
    refine sum_le_sum fun k hk => ?_
    have hk' : 1 ≤ k := (mem_Icc.mp hk).1
    exact ArcRow.bound hc hl hm hp hx hr hw (Nat.mul_pos hk' hq) (magnitude s q k)
  rw [sum_add_distrib,← mul_sum] at ha
  have hx := base_nonneg hl
  have hc' := coeff_pos hc
  refine (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) q.totient)).trans ?_
  rw [mul_add,mul_left_comm (q.totient:ℝ) (2*coeff C*base N/m)]
  refine (add_le_add (main_term hc hl hm hq) (errors hl hn hm hq' hu hw s)).trans ?_
  have hh' : 24*coeff C+33 ≤ 2*kappa C := by unfold kappa; linarith
  exact le_trans (le_of_eq (by ring : 24*coeff C*(N:ℝ)*base N + 3*N*(11*base N) =
    (24*coeff C+33)*N*base N))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg _)) hx)

end
end ArcRows
