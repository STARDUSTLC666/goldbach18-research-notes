import GoldbachCertificates

/-!
# Converting a weighted binary sum to ordered prime pairs
-/

namespace RarePowers
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open scoped ArithmeticFunction.vonMangoldt

def weighted (N : ℕ) := ∑ j ∈ Icc 1 (N-1), Λ j * Λ (N-j)
def remnant (j : ℕ) : ℝ := if j.Prime then 0 else Λ j
def weak (N : ℕ) : Prop :=
  Even N ∧ ((representations N).card:ℝ) * (log N)^2 ≤ N / 8

theorem nonneg (j : ℕ) : 0 ≤ remnant j := by
  unfold remnant
  split <;> positivity

theorem cost (N : ℕ) :
    ∑ j ∈ Icc 1 (N-1), remnant j ≤ Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
  have he : ∀ j, (if ¬j.Prime then Λ j else 0) = remnant j := by
    intro j
    simp [remnant]
  simp_rw [he]
  exact sum_le_sum_of_subset_of_nonneg (fun j hj =>
    mem_Ioc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (Nat.sub_le _ _)⟩)
      (fun j _ _ => nonneg j)

theorem reflect {N j : ℕ} (hj : j ∈ Icc 1 (N-1)) : N-j ∈ Icc 1 (N-1) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem local_bound {N j : ℕ} (hj : j ∈ Icc 1 (N-1)) :
    Λ j * Λ (N-j) ≤ (if j ∈ representations N then (log N)^2 else 0) +
      (remnant j + remnant (N-j))*log N := by
  have hl (n : ℕ) (hn : n ∈ Icc 1 (N-1)) : Λ n ≤ log N :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      (Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans (Nat.sub_le _ _))))
  have hp : 0 ≤ (if j ∈ representations N then (log N)^2 else 0) := by split <;> positivity
  have hq := log_natCast_nonneg N
  have hu := (mem_Icc.mp hj).1
  have hv := (mem_Icc.mp hj).2
  by_cases hj' : j.Prime
  · by_cases hk : (N-j).Prime
    · have hi : j ∈ representations N :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hj'.one_lt,by omega⟩,hj'⟩,hk⟩
      rw [ite_eq_left hi,sq]
      exact (mul_le_mul (hl _ hj) (hl _ (reflect hj)) (by positivity) hq).trans
        (le_add_of_nonneg_right (mul_nonneg (add_nonneg (nonneg _) (nonneg _)) hq))
    refine le_trans ?_ (le_add_of_nonneg_left hp)
    rw [remnant,remnant,ite_eq_left hj',ite_eq_right hk,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (hl _ hj) (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_left hp)
  rw [remnant,ite_eq_right hj']
  exact mul_le_mul (le_add_of_nonneg_right (nonneg _)) (hl _ (reflect hj)) (by positivity)
    (add_nonneg (by positivity) (nonneg _))

theorem upper (N : ℕ) :
    weighted N ≤ (representations N).card * (log N)^2 +
      2 * (Chebyshev.psi N - Chebyshev.theta N) * log N := by
  have he : ∑ j ∈ Icc 1 (N-1), remnant (N-j) = ∑ j ∈ Icc 1 (N-1), remnant j := by
    refine sum_bij (fun j _ => N-j) (fun _ h => reflect h) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj e
      have := (mem_Icc.mp hi).2
      have := (mem_Icc.mp hj).2
      omega
    intro i hi
    exact ⟨N-i,reflect hi,by have := (mem_Icc.mp hi).2; omega⟩
  have hh := sum_le_sum (s:=Icc 1 (N-1)) fun _ hj => local_bound hj
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← sum_mul,sum_add_distrib,he] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (fun _ hn => (mem_filter.mp hn).2))) (sq_nonneg _)) ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [cost N]) (log_natCast_nonneg _)

end
end RarePowers
