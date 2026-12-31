import GoldbachBalanceFamily

/-!
# A full exponential moment retaining every element
-/

namespace BalanceUniform
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitFamily DeficitRow DeficitNonunit BalanceTune BalanceLevels BalanceClean

def constant (C : ℝ) := coeff C + 7
def value (C : ℝ) (N : ℕ) (A : Finset ℕ) (m : ℕ) (U : Finset ℕ) (n : ℕ) :=
  weight C N A m (fiber m (n % m) U)

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < constant C :=
  by unfold constant; linarith only [BalanceClean.positive hc]

theorem overlap (m : ℕ) (U : Finset ℕ) (n : ℕ) :
    load (units m) (fun r => fiber m r U) (fun _ => 1) n ≤ 1 := by
  unfold load
  by_cases hs : n % m ∈ units m
  · rw [sum_eq_single_of_mem (n % m) hs]
    · split <;> simp
    · intro r _ hr
      exact ite_eq_right (fun h => hr (mem_filter.mp h).2.symm)
  rw [sum_eq_zero]
  · exact zero_le_one
  intro r hr
  apply ite_eq_right
  intro h
  have e : n % m = r := (mem_filter.mp h).2
  exact hs (e.symm ▸ hr)

theorem partition {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ∑ n ∈ U, value C N A m U n ≤ constant C * CapacityUpper.sizeScale N := by
  filter_upwards [BalanceFamily.family (ι:=ℕ) hc,BalanceFamily.nonunits hc,ProfileSquares.asymptotics]
    with N hf hn h
  intro D A hs ht U hU m hm
  have hv : admissible N D A (units m) (fun _ => m) (fun r => fiber m r U) := by
    intro r _
    have hi : fiber m r U ⊆ U := filter_subset _ _
    exact ⟨hU.imp (hi.trans ·) (hi.trans ·),hm,r,fun n h' => (mem_filter.mp h').2⟩
  have h₁ := hf D A hs ht _ _ _ hv (fun _ => 1) (fun _ _ => zero_le_one)
    1 zero_le_one (fun n _ => overlap m U n)
  have hφ : 0 < (m.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm.1)
  simp only [one_mul,sum_const,nsmul_eq_mul,show (units m).card = m.totient from rfl,
    ← mul_div_assoc,div_self hφ.ne',mul_one] at h₁
  have he : ∑ n ∈ U, value C N A m U n =
      ∑ r ∈ range m, ((fiber m r U).card:ℝ) * weight C N A m (fiber m r U) := by
    have hi : ∀ n ∈ U, n % m ∈ range m := fun n _ => mem_range.mpr (Nat.mod_lt n hm.1)
    rw [← sum_fiberwise_of_maps_to (g:=fun n => n % m) hi]
    refine sum_congr rfl fun r _ => ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun n hn => by rw [value,(mem_filter.mp hn).2]
  rw [he,← sum_sdiff (show units m ⊆ range m from filter_subset _ _)]
  have h₂ := hn D A hs ht U hU m hm
  have h₃ := (DeficitRate.scales h.2.1 h.2.2.1).1
  have h₄ := le_mul_of_one_le_right (show 0 ≤ log N * SliceTail.err N by
    unfold SliceTail.err; positivity) h.2.1
  unfold constant
  linarith only [h₁,h₂,h₃,h₄]

end
end BalanceUniform
