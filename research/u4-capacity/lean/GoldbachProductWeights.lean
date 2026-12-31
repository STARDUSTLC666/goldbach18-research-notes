import GoldbachProductAtoms

/-!
# Bernoulli weights and a logarithmic truncation that permits full and empty rows
-/

namespace ProductWeights
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies

def mix (P J : Finset ℕ) (f g : ℕ → ℝ) :=
  ∏ p ∈ P, if p ∈ J then f p else g p

theorem expand (P : Finset ℕ) (f g : ℕ → ℝ) :
    ∑ J ∈ P.powerset, mix P J f g = ∏ p ∈ P, (f p + g p) := by
  rw [prod_add]
  apply sum_congr rfl
  intro J hj
  have e : P.filter (fun p => p ∈ J) = J := by
    ext p
    exact mem_filter.trans ⟨And.right,fun h => ⟨mem_powerset.mp hj h,h⟩⟩
  have d : P.filter (fun p => p ∉ J) = P \ J := by ext p; simp
  rw [mix,prod_ite,e,d]

def law (P : Finset ℕ) (R : Table) (J : Finset ℕ) :=
  mix P J (freq R) (fun p => 1-freq R p)

def valid (P : Finset ℕ) (R : Table) := good P ∧ ∀ p ∈ P, R p ⊆ range p

theorem total (P : Finset ℕ) (R : Table) : ∑ J ∈ P.powerset, law P R J = 1 := by
  unfold law
  rw [expand]
  simp

theorem pos {P : Finset ℕ} {R : Table} (h : valid P R) (J : Finset ℕ) :
    0 ≤ law P R J := by
  refine prod_nonneg fun p hp => ?_
  obtain ⟨ha,hb⟩ := rate (h.1 p hp).pos (h.2 p hp)
  split
  · exact ha
  exact sub_nonneg.mpr hb

theorem marginal {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) (R : Table) :
    (∑ J ∈ P.powerset, if p ∈ J then law P R J else 0) = freq R p := by
  have h := notMem_erase p P
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert h]
  have hi (J : Finset ℕ) (hj : J ∈ (P.erase p).powerset) : p ∉ J :=
    fun e => h (mem_powerset.mp hj e)
  rw [sum_eq_zero (fun J hj => ite_eq_right (hi J hj)),zero_add]
  conv_rhs => rw [← mul_one (freq R p),← total (P.erase p) R,mul_sum]
  refine sum_congr rfl fun J _ => ?_
  simp only [law,mix,prod_insert h,mem_insert_self,ite_true]
  congr 1
  refine prod_congr rfl fun q hq => ?_
  simp [(mem_erase.mp hq).1]

def load (P : Finset ℕ) (R : Table) := ∑ p ∈ P, log p * freq R p
def cuts (P : Finset ℕ) (z : ℕ) := P.powerset.filter (fun J => value J ≤ z)
def share (P : Finset ℕ) (R : Table) (z : ℕ) := ∑ J ∈ cuts P z, law P R J

theorem expectation {P : Finset ℕ} (hp : good P) (R : Table) :
    ∑ J ∈ P.powerset, log (value J) * law P R J = load P R := by
  unfold load
  calc
    _ = ∑ J ∈ P.powerset, ∑ p ∈ P,
        log p * (if p ∈ J then law P R J else 0) := by
      refine sum_congr rfl fun J hj => ?_
      have h : P.filter (fun p => p ∈ J) = J := by
        ext p
        exact mem_filter.trans ⟨And.right,fun e => ⟨mem_powerset.mp hj e,e⟩⟩
      rw [TruncatedProducts.log_value (hp.sub (mem_powerset.mp hj)),sum_mul]
      simp only [mul_ite,mul_zero,← sum_filter,h]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun p hp => by rw [← mul_sum,marginal hp R]

theorem half {P : Finset ℕ} {R : Table} (h : valid P R) {z : ℕ} (hz : 1 < z)
    (hc : 2 * load P R ≤ log z) : 1/2 ≤ share P R z := by
  have hh : log z * (∑ J ∈ P.powerset, law P R J) ≤
      (∑ J ∈ P.powerset, log (value J) * law P R J) + log z * share P R z := by
    rw [share,cuts,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun J _ => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg (log_natCast_nonneg _) (pos h J))
    next he =>
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log
        (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (le_of_not_ge he))) (pos h J)
  rw [total,expectation h.1] at hh
  apply le_of_mul_le_mul_left _ (Real.log_pos (show (1:ℝ) < z by exact_mod_cast hz))
  linarith

end
end ProductWeights
