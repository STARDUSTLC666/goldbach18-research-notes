import GoldbachRowSquares

/-!
# Paying once for all outside rows and the character-transfer losses
-/

namespace RowBridge
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeRows FreeTarget PairedAsymptotic RowRare
open MarkedUniform (levelZ)

theorem tail {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ hz : 1 ≤ levelZ N, ∀ D A : Finset ℕ, Shape N D A →
    Tests C N D A → ∀ I ⊆ mods N, ∀ r : ℕ → ℕ, ∀ f : ℕ → Rule,
    ∀ a : ∀ m, Model (levelZ N) (f m),
    (∑ m ∈ I, ∑ n ∈ outside C N A, rowWeight (r m) m ((a m).kern hz) n) ≤
      SliceTail.err N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [RowRare.total hc,ClassParameters.levels,ProfileSquares.asymptotics,
    hg.eventually (eventually_ge_atTop ((2:ℝ)^33))] with N hw hv h hl
  intro hz D A hs ht I hi r f a
  let B := outside C N A
  let F (v : ℕ × ℕ) := rowWeight (r v.1) v.1 ((a v.1).kern hz) v.2
  let g (v : ℕ × ℕ) : ℝ := if v.2 % v.1 = r v.1 then 1 else 0
  have h₁ : ∑ v ∈ I ×ˢ B, g v ^ 2 ≤ N/(log N)^100 := by
    rw [sum_product,sum_comm]
    have hh (v : ℕ × ℕ) : g v ^ 2 = g v := by unfold g; split <;> norm_num
    simp only [hh]
    exact hw D A hs ht I hi r
  have h₂ : ∑ v ∈ I ×ˢ B, (F v)^2 ≤ N*(log N)^36 := by
    have hsub : B ⊆ range N := fun n h' =>
      mem_range.mpr (hs.2.1 n (mem_sdiff.mp h').1).2.1
    rw [sum_product]
    exact (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => sq_nonneg _)).trans (RowSquares.sum_sq h.1 hz hv.2.1 hl hi r a)
  have he (v : ℕ × ℕ) : g v * F v = F v := by
    unfold g F rowWeight
    split <;> simp
  have hu := sum_mul_sq_le_sq_mul_sq (I ×ˢ B) g F
  simp only [he] at hu
  have hp := zero_lt_one.trans_le h.2.1
  have h₃ := hu.trans (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [sum_product] at h₃
  unfold SliceTail.err
  apply le_of_sq_le_sq _ (by positivity)
  refine h₃.trans ?_
  rw [show (N:ℝ)/log N^100*(N*log N^36) = (N:ℝ)^2/log N^64 by field_simp,
    div_pow,← pow_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_right₀ h.2.1 (by decide))

theorem transfer {C : ℝ} {N z m : ℕ} {D A : Finset ℕ} {f : Rule}
    (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N) (hz : 1 ≤ z) (hz' : z^2 ≤ level N)
    (hs : Shape N D A) (ht : Tests C N D A) (hm : m ∈ mods N) (r : ℕ) (a : Model z f) :
    (∑ n ∈ D, rowWeight r m (a.kern hz) n) - (∑ n ∈ A, rowWeight r m (a.kern hz) n) ≤
      4 * (level N:ℝ)^4 * (tolerance C N + 1) := by
  have hx := (one_le_pow₀ hz).trans hz'
  have h := FreeTransfer.transfer hz m (f:=fun _ => f) (fun _ => a) {r} hc hn hl hs ht
    (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans
    (pow_le_pow_right₀ hx (by decide : 2 ≤ 3))) hz'
  simpa only [FreeTransfer.selected,sum_filter,mem_singleton,
    FreeTransfer.weight,rowWeight] using h

theorem count {N : ℕ} {I : Finset ℕ} (hi : I ⊆ mods N) :
    (I.card:ℝ) ≤ (level N:ℝ)^2 := by
  have h := card_le_card hi
  rw [mods,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem payment {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ I ⊆ mods N,
    (∑ _m ∈ I, 4*(level N:ℝ)^4*(tolerance C N+1)) ≤ 8*SliceTail.err N := by
  filter_upwards [SliceTail.overhead hc] with N h
  intro I hi
  have hp : 0 ≤ tolerance C N := by
    have := Real.log_natCast_nonneg N
    unfold tolerance
    positivity
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (count hi) (by positivity)).trans ?_
  linarith only [h]

end
end RowBridge
