import GoldbachProductTail
import GoldbachProductCosts

/-!
# The weighted bound on both sides of each admissible swap
-/

namespace ProductEstimate
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductWeights ProductCosts ProductException ProductSeries
  ProductWindow ProductTransfer ProductSum DivisorMoments

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∀ d < N, d ∉ exceptional C N A →
    ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 → tau m ≤ (log N)^22 →
    ∀ z : ℕ, 1 < z → z^2 ≤ level N → ∀ P R, valid P R → m.Coprime (value P) →
    mass P R ≤ 5*log (log N) →
    (∑ n ∈ S, weight P R z m (d % m) n) ≤
      factor C * volume N * (density P R * share P R z / m) + 5 * SliceTail.err N / m := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ProductCosts.main hc,ProfileSquares.asymptotics,SliceTail.overhead hc,
    hg.eventually (eventually_ge_atTop 2), eventually_gt_atTop 1] with N hp h ho hl hn
  intro D A hs ht S hS d hd hd' m hm hx hτ z hz hz' P R hv hcop hμ
  let F := weight P R z m (d % m)
  have hE := average hv hm (Nat.mod_lt d hm) hcop z
  have he : 0 ≤ density P R * share P R z / m := hE ▸
    (show 0 ≤ mean (m*value P) F from div_nonneg
      (sum_nonneg fun _ _ => nonneg _ _ _ _ _ _) (Nat.cast_nonneg _))
  have hh : series (m*value P) (z^2) (m*z^2) F :=
    on_row (square (short hv z)) hm (d % m)
  have h₁ : (1:ℝ) ≤ level N := by exact_mod_cast (one_le_pow₀ hz.le).trans hz'
  have h₂ : ((m*z^2:ℕ):ℝ) ≤ lower (C+264) N := by
    have hm' : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hx
    rw [Nat.cast_mul]
    exact (mul_le_mul hm' (Nat.cast_le.mpr hz') (Nat.cast_nonneg _) (by positivity)).trans
      ((show (level N:ℝ)^2 * level N ≤ (level N:ℝ)^4 by
        rw [← pow_succ]; exact pow_le_pow_right₀ h₁ (by decide)).trans hp.1)
  have h₃ := ProductBand.core_bound hh (Nat.mul_pos hm hv.1.pos) (nonneg _ _ _ _ _)
    (by exact_mod_cast hn) h₂ ((Nat.cast_pos.mpr (Nat.mul_pos hm (one_le_pow₀ hz.le))).trans_le h₂)
    hp.2.2.1 hs.2.1 he hE.le
  obtain ⟨h₄,h₅⟩ := charge hc h.2.1 hm hx hz' ho
  have h₆ := ProductTail.tail hs hd hd' h.1 hl hm hx hτ hz' hv hcop hμ
  have h₇ : (∑ n ∈ S, F n) ≤ (∑ n ∈ A, F n) + 2*SliceTail.err N/m := by
    rcases hS with hS|hS
    · exact (sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => nonneg _ _ _ _ _ _)).trans
        ((ProductTransfer.transfer hs ht (h₂.trans hp.2.1) hh).trans (add_le_add le_rfl h₄))
    have := zero_lt_one.trans_le h.2.1
    refine (sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => nonneg _ _ _ _ _ _)).trans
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
end ProductEstimate
