import GoldbachDeficitClean
import GoldbachDeficitDual
import GoldbachDeficitLower

/-!
# Allow every input element, with a single debit for the common exceptional set
-/

namespace DeficitFull
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows DeficitMass DeficitDensity DeficitAverage DeficitRow DeficitClean DeficitLower
  PrimeFamilies ExplicitCertificates

def debris (C : ℝ) (N : ℕ) (A U : Finset ℕ) : ℝ := (U ∩ omitted C N A).card

theorem extend {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ∀ r, (∀ n ∈ U, n % m = r) → ∀ B ⊆ usable N m, ∀ R : Table, valid B R →
    charge B R ≤ 5 * log (cutoff N) → ∀ a : ℕ → ℝ, (∀ p ∈ B, 0 ≤ a p) →
      ∑ n ∈ U, exp (-penalty B R a n) ≤
        DeficitRow.price C N m * exp (-gain B R a) + (loss C N m + debris C N A U) := by
  filter_upwards [DeficitDual.main hc,DeficitClean.rough hc,ProfileSquares.asymptotics]
    with N hh hu h
  intro D A hs ht U hU m hm r hr B hi R hR hw a ha
  let T := U \ omitted C N A
  let V := U ∩ omitted C N A
  let f := fun n => exp (-penalty B R a n)
  have hf : ∑ n ∈ V, f n ≤ debris C N A U := by
    have hp (n : ℕ) (_ : n ∈ V) : f n ≤ 1 := by
      apply exp_le_one_iff.mpr
      exact neg_nonpos.mpr (sum_nonneg fun p hp => by split; exact ha p hp; exact le_rfl)
    simpa [debris,V] using sum_le_sum hp
  have h₁ : ∑ n ∈ T, f n ≤ DeficitRow.price C N m * exp (-gain B R a) + loss C N m := by
    rcases eq_empty_or_nonempty T with he|⟨d,hd⟩
    · rw [he,sum_empty]
      have hl := zero_lt_one.trans_le h.2.1
      have hn := ProductLimit.nonnegative hc
      exact add_nonneg (mul_nonneg (DeficitDual.price_nn hc h.2.1 m) (exp_pos _).le)
        (by unfold loss SliceTail.err; positivity)
    have hf' : T ⊆ U := sdiff_subset
    have hd' := hf' hd
    have hd₁ : d < N := hU.elim (fun hu => (hs.1 _ (hu hd')).2)
      (fun hu => (hs.2.1 _ (hu hd')).2.1)
    have hd₂ : d ∉ ProductException.exceptional C N A := fun he =>
      (mem_sdiff.mp hd).2 (mem_union_left _ (mem_union_left _ he))
    exact hh D A hs ht T (hU.imp (hf'.trans ·) (hf'.trans ·)) (hu D A hs U hU)
      d hd₁ hd₂ m hm (fun n hn => (hr n (hf' hn)).trans (hr d hd').symm) B hi R hR hw a ha
  have h₂ : ∑ n ∈ T, f n + ∑ n ∈ V, f n = ∑ n ∈ U, f n := by
    have he : T = U \ V := by ext; simp [T,V]
    rw [he,sum_sdiff inter_subset_left]
  rw [← add_assoc]
  exact h₂.symm.le.trans (add_le_add h₁ hf)

theorem half {B : Finset ℕ} {R : Table} (hg : good B) (hr : valid B R) :
    total B R / 2 ≤ gain B R (fun _ => 1) := by
  have hh : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  rw [total,sum_div]
  refine sum_le_sum fun p hp => ?_
  unfold chance
  linarith only [mul_le_mul_of_nonneg_right hh (range_share (hg p hp) (hr p hp)).1]

end
end DeficitFull
