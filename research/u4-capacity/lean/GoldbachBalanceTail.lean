import GoldbachBalanceUniform

/-!
# The U4 scale for all elements in rows with large triangular discrimination
-/

namespace BalanceTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open DeficitRow DeficitRate BalanceClean BalanceUniform PairedAsymptotic DivisorMoments
open BalanceTune (discrepancy amount score)

def threshold (N : ℕ) := 16 * log (log N / log (log N))
def energy (C : ℝ) (N : ℕ) (A : Finset ℕ) (m : ℕ) (U : Finset ℕ) :=
  BalanceTune.discrepancy N m (clean C N A U)
def largeRows (C : ℝ) (N : ℕ) (A : Finset ℕ) (m : ℕ) (U : Finset ℕ) :=
  U.filter fun n => threshold N ≤ energy C N A m (fiber m (n % m) U)

theorem high {C : ℝ} {N m : ℕ} {A U : Finset ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N))
    (hd : threshold N ≤ energy C N A m U) : log N / log (log N) ≤ weight C N A m U := by
  have hp := zero_lt_one.trans_le hl
  have hq := zero_lt_one.trans_le hll
  have hh := log_le_log (div_pos hp hq) (div_le_self hp.le hll)
  rw [weight,score,amount,← log_le_iff_le_exp (div_pos hp hq),le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  unfold threshold energy at hd
  exact le_min (by linarith) (by linarith)

theorem tail {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → ∀ m, permitted N m →
    ((largeRows C N A m U).card:ℝ) ≤ constant C * scale N := by
  filter_upwards [BalanceUniform.partition hc,ProfileSquares.asymptotics] with N hh h
  intro D A hs ht U hU m hm
  have hl := zero_lt_one.trans_le h.2.1
  have hll := zero_lt_one.trans_le h.2.2.1
  have hi : largeRows C N A m U ⊆ U := filter_subset _ _
  have h₁ (n : ℕ) (hn : n ∈ largeRows C N A m U) : log N / log (log N) ≤ value C N A m U n :=
    high h.2.1 h.2.2.1 (mem_filter.mp hn).2
  have h₂ := ((sum_le_sum h₁).trans (sum_le_sum_of_subset_of_nonneg hi
    fun n _ _ => (exp_pos _).le)).trans (hh D A hs ht U hU m hm)
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ (div_pos hll hl).le
  rw [mul_assoc,div_mul_div_cancel₀ hll.ne',div_self hl.ne',mul_one,mul_assoc,
    (scales h.2.1 h.2.2.1).2.2] at h₃
  exact h₃

theorem global {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
    constant C * scale N < U.card → energy C N A 1 U < threshold N := by
  filter_upwards [tail hc,ProfileSquares.asymptotics,ClassParameters.levels] with N hh h hv
  intro D A hs ht U hU hu
  have hm : permitted N 1 := ⟨le_rfl,one_le_pow₀ ((one_le_pow₀ hv.1).trans hv.2.1),
    by simpa [tau] using one_le_pow₀ (n:=22) h.2.1⟩
  by_contra! he
  have h₁ : largeRows C N A 1 U = U := by
    apply filter_true_of_mem
    intro n _
    have hx : fiber 1 (n % 1) U = U := filter_true_of_mem (fun _ _ => Nat.modEq_one)
    exact hx.symm ▸ he
  exact hu.not_ge (by simpa [h₁] using hh D A hs ht U hU 1 hm)

end
end BalanceTail
