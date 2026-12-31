import GoldbachDeficitRate

/-!
# Fractional row families can overlap across both columns of the same swap
-/

namespace DeficitFamily
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitFull DeficitRate DeficitRow DeficitClean PairedAsymptotic

variable {ι : Type}

def admissible (N : ℕ) (D A : Finset ℕ) (I : Finset ι) (m : ι → ℕ)
    (U : ι → Finset ℕ) : Prop :=
  ∀ i ∈ I, (U i ⊆ D ∨ U i ⊆ A) ∧ permitted N (m i) ∧ ∃ r, ∀ n ∈ U i, n % m i = r

def load (I : Finset ι) (U : ι → Finset ℕ) (w : ι → ℝ) (n : ℕ) :=
  ∑ i ∈ I, if n ∈ U i then w i else 0

def bill (N : ℕ) (I : Finset ι) (m : ι → ℕ) (U : ι → Finset ℕ) (w : ι → ℝ) :=
  ∑ i ∈ I, w i * cost N (m i) (U i)

theorem count (I : Finset ι) (U : ι → Finset ℕ) (w : ι → ℝ) (B : Finset ℕ) :
    ∑ n ∈ B, load I U w n = ∑ i ∈ I, w i * ((U i ∩ B).card:ℝ) := by
  unfold load
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul,mul_comm]

theorem family {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ (I : Finset ι) (m : ι → ℕ) (U : ι → Finset ℕ), admissible N D A I m U →
    ∀ w : ι → ℝ, (∀ i ∈ I, 0 ≤ w i) → ∀ H : ℝ, 0 ≤ H →
    (∀ n ∈ omitted C N A, load I U w n ≤ H) →
      ∑ i ∈ I, w i * ((U i).card:ℝ) ≤
        coefficient C * CapacityUpper.sizeScale N * bill N I m U w +
          10 * log N * SliceTail.err N * H := by
  filter_upwards [local_bound hc,DeficitClean.size hc] with N h he
  intro D A hs ht I m U hu w hw H hH hy
  have h₁ (i : ι) (hi : i ∈ I) :
      w i * ((U i).card:ℝ) ≤ coefficient C * CapacityUpper.sizeScale N * (w i * cost N (m i) (U i)) +
        2 * log N * (w i * debris C N A (U i)) := by
    obtain ⟨hU,hm,r,hr⟩ := hu i hi
    exact (mul_le_mul_of_nonneg_left (h D A hs ht (U i) hU (m i) hm r hr)
      (hw i hi)).trans_eq (by ring)
  have h₂ := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₂
  have h₃ := sum_le_sum hy
  rw [count,sum_const,nsmul_eq_mul] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_right (he D A hs ht) hH)
  refine h₂.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left h₄ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (log_natCast_nonneg _))).trans_eq (by ring)

theorem covered {I : Finset ι} {U : ι → Finset ℕ} {w : ι → ℝ} {S : Finset ℕ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∀ n ∈ S, 1 ≤ load I U w n) :
    (S.card:ℝ) ≤ ∑ i ∈ I, w i * ((U i).card:ℝ) := by
  have hh := sum_le_sum hs
  rw [count,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card inter_subset_left)) (hw i hi))

end
end DeficitFamily
