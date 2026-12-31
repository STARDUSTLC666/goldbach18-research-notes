import GoldbachBalanceClean

/-!
# One estimate for overlapping progressions from both columns
-/

namespace BalanceFamily
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitClean DeficitFull DeficitRow BalanceLevels BalanceTune BalanceClean
  DeficitFamily DeficitNonunit

variable {ι : Type}

theorem family {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ (I : Finset ι) (m : ι → ℕ) (U : ι → Finset ℕ), admissible N D A I m U →
    ∀ w : ι → ℝ, (∀ i ∈ I, 0 ≤ w i) → ∀ H : ℝ, 0 ≤ H →
    (∀ n ∈ omitted C N A, load I U w n ≤ H) →
      ∑ i ∈ I, w i * ((U i).card * weight C N A (m i) (U i)) ≤
        coeff C * CapacityUpper.sizeScale N * (∑ i ∈ I, w i / (m i).totient) +
          5 * log N * SliceTail.err N * H := by
  filter_upwards [BalanceClean.row hc,DeficitClean.size hc] with N h he
  intro D A hs ht I m U hu w hw H hH hy
  have h₁ (i : ι) (hi : i ∈ I) :
      w i * ((U i).card * weight C N A (m i) (U i)) ≤
        coeff C * CapacityUpper.sizeScale N * (w i / (m i).totient) +
          log N * (w i * debris C N A (U i)) := by
    obtain ⟨hU,hm,r,hr⟩ := hu i hi
    exact (mul_le_mul_of_nonneg_left (h D A hs ht (U i) hU (m i) hm r hr)
      (hw i hi)).trans_eq (by ring)
  have h₂ := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₂
  have h₃ := sum_le_sum hy
  rw [DeficitFamily.count,sum_const,nsmul_eq_mul] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (he D A hs ht) hH)
  refine h₂.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left h₄ (log_natCast_nonneg _)).trans_eq (by ring)

theorem nonunits {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
      ∑ r ∈ range m \ units m, ((fiber m r U).card:ℝ) * weight C N A m (fiber m r U) ≤
        2 * log N * SliceTail.err N := by
  filter_upwards [budget hc,eventually_ready] with N hh h
  intro D A hs ht U hU m hm
  obtain ⟨hx,hy⟩ := hh m hm
  have hl := zero_lt_one.trans_le h.hl
  have hp : 0 ≤ tolerance C N + 1 := by unfold tolerance; positivity
  have hi : range m \ units m ⊆ range m := sdiff_subset
  have hk (r : ℕ) (hr : r ∈ range m \ units m) : ¬m.Coprime r :=
    fun he => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hi hr,he⟩)
  refine (sum_le_sum fun r hr => mul_le_mul (single hs ht hU hm.1 hx (hk r hr))
    (BalanceTune.bounds h m (clean C N A (fiber m r U))).2 (exp_pos _).le hp).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have h₁ := (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans_eq (card_range m))) hp).trans hy
  exact (mul_le_mul_of_nonneg_right h₁ hl.le).trans_eq (by ring)

end
end BalanceFamily
