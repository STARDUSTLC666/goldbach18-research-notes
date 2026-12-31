import GoldbachBalanceWindow

/-!
# Transferring short nonnegative weights to both sets
-/

namespace BalanceTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductCosts ProductException ProductSeries ProductTransfer DivisorMoments
open PairedAsymptotic

theorem charge {C : ℝ} {N m : ℕ} (hc : 0 ≤ C)
    (hl : 1 ≤ log N) (hm : 1 ≤ m) (hx : m ≤ level N ^ 2)
    (ho : (level N:ℝ)^6 * (tolerance C N + 1) ≤ 2 * SliceTail.err N) :
    (level N:ℝ)*((m*level N:ℕ):ℝ)*(tolerance C N+1) ≤ 2 * SliceTail.err N / m ∧
    sqrt N * ((level N:ℝ)*((m*level N:ℕ):ℝ)) ≤ 2 * SliceTail.err N / m := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ht : sqrt N ≤ tolerance C N + 1 := (le_mul_of_one_le_right (sqrt_nonneg _)
    (Real.one_le_rpow hl hc)).trans (le_add_of_nonneg_right zero_le_one)
  have h : (level N:ℝ)*((m*level N:ℕ):ℝ)*(tolerance C N+1) ≤ 2 * SliceTail.err N / m := by
    rw [le_div_iff₀' hp,← mul_assoc]
    refine le_trans ?_ ho
    apply mul_le_mul_of_nonneg_right _ ((sqrt_nonneg _).trans ht)
    have h₁ : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hx
    rw [Nat.cast_mul]
    refine le_trans ?_ (show (level N:ℝ)^2 * ((level N:ℝ)*((level N:ℝ)^2 * level N)) =
        (level N:ℝ)^6 by ring).le
    gcongr
  refine ⟨h,le_trans ?_ h⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ht (by positivity)


theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∀ d < N, d ∉ exceptional C N A →
    ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 → tau m ≤ (log N)^22 →
    ProductCount.row m d S → ∀ P : ℕ, 0 < P → m.Coprime P → ∀ f : ℕ → ℝ,
    series P (level N) (level N) f → (∀ n, 0 ≤ f n) →
    mean P (fun n => (f n)^2) ≤ (log N)^75 →
    (∑ n ∈ S, f n) ≤ factor C * volume N * (mean P f / m) + 5 * SliceTail.err N / m := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProductCosts.main hc,ProfileSquares.asymptotics,SliceTail.overhead hc,
    hg.eventually (eventually_ge_atTop 2), eventually_gt_atTop 1] with N hp h ho hl hn
  intro D A hs ht S hS d hd hd' m hm hx hτ hr P hP hcop f hf hn' hμ
  let F := onRow m (d % m) f
  have hF (n : ℕ) : 0 ≤ F n := by
    unfold F onRow
    split
    · exact hn' _
    exact le_rfl
  have hE := row_mean hP hm (Nat.mod_lt d hm) hcop (BalanceWindow.periodic hf)
  have he : 0 ≤ mean P f / m := div_nonneg
    (div_nonneg (sum_nonneg fun _ _ => hn' _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hh : series (m*P) (level N) (m*level N) F := on_row hf hm (d % m)
  have h₁' : 1 ≤ level N := Nat.pos_of_ne_zero (fun e => by rw [e] at hx; simp at hx; omega)
  have h₁ : (1:ℝ) ≤ level N := by exact_mod_cast h₁'
  have h₂ : ((m*level N:ℕ):ℝ) ≤ lower (C+264) N := by
    have hm' : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hx
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg _)).trans
      ((show (level N:ℝ)^2 * level N ≤ (level N:ℝ)^4 by
        rw [← pow_succ]; exact pow_le_pow_right₀ h₁ (by decide)).trans hp.1)
  have h₃ := ProductBand.core_bound hh (Nat.mul_pos hm hP) hF
    (by exact_mod_cast hn) h₂ ((Nat.cast_pos.mpr (Nat.mul_pos hm h₁')).trans_le h₂)
    hp.2.2.1 hs.2.1 he hE.le
  obtain ⟨h₄,h₅⟩ := charge hc h.2.1 hm hx ho
  have h₆ := BalanceWindow.tail hs hd hd' h.1 hl hm hx hτ hP hcop hf hμ
  have hS' : (∑ n ∈ S, f n) = ∑ n ∈ S, F n :=
    sum_congr rfl fun n h => (ite_eq_left (hr n h)).symm
  rw [hS']
  have h₇ : (∑ n ∈ S, F n) ≤ (∑ n ∈ A, F n) + 2*SliceTail.err N/m := by
    rcases hS with hS|hS
    · exact (sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => hF n)).trans
        ((ProductTransfer.transfer hs ht (h₂.trans hp.2.1) hh).trans (add_le_add le_rfl h₄))
    have := zero_lt_one.trans_le h.2.1
    refine (sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => hF n)).trans
      (le_add_of_nonneg_right ?_)
    unfold SliceTail.err
    positivity
  have h₈ : (∑ n ∈ RowRare.outside C N A, F n) + (∑ n ∈ core (C+264) N A, F n) =
      ∑ n ∈ A, F n := sum_sdiff (fun _ h => (mem_core.mp h).1)
  rw [mul_right_comm (6*(N:ℝ)/log N)] at h₃
  have h₉ := h₃.trans (add_le_add (mul_le_mul_of_nonneg_right hp.2.2.2 he) h₅)
  unfold F at *
  rw [mul_div_assoc 2] at h₇ h₉
  rw [mul_div_assoc 5]
  linarith only [h₆,h₇,h₈,h₉]

end
end BalanceTransfer
