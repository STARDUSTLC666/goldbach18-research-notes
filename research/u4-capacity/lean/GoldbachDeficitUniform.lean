import GoldbachDeficitNonunit

/-!
# Exponential moments over the full partition for each admissible modulus
-/

namespace DeficitUniform
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitMoment DeficitFamily DeficitRate DeficitRow DeficitNonunit PairedAsymptotic

def constant (C : ℝ) := coefficient C + 12
def value (N m : ℕ) (U : Finset ℕ) (n : ℕ) := score N m (fiber m (n % m) U)

theorem charge (N m : ℕ) (U : Finset ℕ) (hm : 1 ≤ m) :
    bill N (units m) (fun _ => m) (fun r => fiber m r U) (fun r => score N m (fiber m r U)) = 1 := by
  have hh (r : ℕ) (_ : r ∈ units m) :
      score N m (fiber m r U) * cost N m (fiber m r U) = 1/(m.totient:ℝ) := by
    have hs : 0 < score N m (fiber m r U) := exp_pos _
    rw [cost,← mul_div_assoc,mul_inv_cancel₀ hs.ne']
  have hφ : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  rw [bill,sum_congr rfl hh,sum_const,nsmul_eq_mul,
    show (units m).card = m.totient from rfl,← mul_div_assoc,mul_one,div_self hφ.ne']

theorem overlap {N : ℕ} (hl : 1 ≤ log N) (m : ℕ) (U : Finset ℕ) (n : ℕ) :
    load (units m) (fun r => fiber m r U) (fun r => score N m (fiber m r U)) n ≤ log N := by
  unfold load
  by_cases hs : n % m ∈ units m
  · rw [sum_eq_single_of_mem (n % m) hs]
    · split
      · exact (bounds hl m _).2
      exact zero_le_one.trans hl
    · intro r _ hr
      exact ite_eq_right (fun h => hr (mem_filter.mp h).2.symm)
  rw [sum_eq_zero]
  · exact zero_le_one.trans hl
  intro r hr
  apply ite_eq_right
  intro h
  have e : n % m = r := (mem_filter.mp h).2
  exact hs (e.symm ▸ hr)

theorem partition {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ∑ n ∈ U, value N m U n ≤ constant C * CapacityUpper.sizeScale N := by
  filter_upwards [family (ι:=ℕ) hc,DeficitNonunit.total hc,ProfileSquares.asymptotics]
    with N hf hn h
  intro D A hs ht U hU m hm
  have hl := zero_lt_one.trans_le h.2.1
  have hv : admissible N D A (units m) (fun _ => m) (fun r => fiber m r U) := by
    intro r _
    have hi : fiber m r U ⊆ U := filter_subset _ _
    exact ⟨hU.imp (hi.trans ·) (hi.trans ·),hm,r,fun n h' => (mem_filter.mp h').2⟩
  have h₁ := hf D A hs ht _ _ _ hv (fun r => score N m (fiber m r U))
    (fun _ _ => (exp_pos _).le) _ hl.le (fun n _ => overlap h.2.1 m U n)
  rw [charge N m U hm.1,mul_one] at h₁
  have he : ∑ n ∈ U, value N m U n =
      ∑ r ∈ range m, ((fiber m r U).card:ℝ) * score N m (fiber m r U) := by
    have hi : ∀ n ∈ U, n % m ∈ range m := fun n _ => mem_range.mpr (Nat.mod_lt n hm.1)
    rw [← sum_fiberwise_of_maps_to (g:=fun n => n % m) hi]
    refine sum_congr rfl fun r _ => ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun n hn => by rw [value,(mem_filter.mp hn).2]
  rw [he,← sum_sdiff (show units m ⊆ range m from filter_subset _ _)]
  have hu : ∑ r ∈ units m, ((fiber m r U).card:ℝ) * score N m (fiber m r U) ≤
      coefficient C * CapacityUpper.sizeScale N + 10 * log N * SliceTail.err N * log N := by
    simpa only [mul_comm (score N m _) _] using h₁
  have h₂ := hn D A hs ht U hU m hm
  have h₃ := (scales h.2.1 h.2.2.1).1
  have h₄ := le_mul_of_one_le_right (show 0 ≤ log N * SliceTail.err N by
    unfold SliceTail.err; positivity) h.2.1
  unfold constant
  linarith only [hu,h₂,h₃,h₄]

end
end DeficitUniform
