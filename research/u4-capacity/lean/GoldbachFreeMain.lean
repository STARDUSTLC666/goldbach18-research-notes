import GoldbachFreeTail

/-!
# The cost of any chosen family of rows
-/

namespace FreeMain
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeTarget MarkedUniform PairedAsymptotic MaskCapacity FreeTransfer

def coeff (C : ℝ) := 6*2097152*(2*(C+264)+12)

theorem coeff_pos {C : ℝ} (hC : 0 ≤ C) : 0 < coeff C := by
  unfold coeff
  positivity

def charge (C : ℝ) (N m : ℕ) (f : Rule) := coeff C * base N * f.cost N / m

theorem charge_nonneg {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hl : 1 ≤ log N) (m : ℕ) (f : Rule) :
    0 ≤ charge C N m f :=
  div_nonneg (mul_nonneg (mul_nonneg (coeff_pos hC).le (base_nonneg hl))
    (zero_le_one.trans (f.one N))) (Nat.cast_nonneg _)

theorem overhead {N m : ℕ} (hn : 1 ≤ N) (hl : 1 ≤ log N) (hm : m ≤ level N ^ 3)
    (hq : levelZ N ^ 2 ≤ level N) (hw : (log N)^5 ≤ level N) :
    (m:ℝ)*(sqrt N*((levelZ N ^ 2:ℕ):ℝ)^4) ≤ unitError N := by
  have h₁ : (m:ℝ) ≤ (level N:ℝ)^3 := by exact_mod_cast hm
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr hq
  have := zero_lt_one.trans_le hl
  rw [unitError,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (level N:ℝ)^3*(sqrt N*(level N:ℝ)^4) * level N := by gcongr
    _ = sqrt N*(level N:ℝ)^8 := by ring
    _ ≤ sqrt N*sqrt N := mul_le_mul_of_nonneg_left (level_power hn) (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem per_row {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ hz : 1 ≤ levelZ N, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ A : Finset ℕ, (∀ n ∈ A, n < N) → ∀ r : ℕ, ∀ f : Rule, ∀ a : Model (levelZ N) f,
    (∑ n ∈ core (C+264) N A, FreeRows.rowWeight r m (a.kern hz) n) ≤
      charge C N m f + sqrt N*((levelZ N ^ 2:ℕ):ℝ)^4 := by
  let U := C+264
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨K,_,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [FreeTarget.energy,ProfileSquares.asymptotics,ClassParameters.levels,
    eventually_gt_atTop 1,scale_bound U,CapacityUpper.lower_wide U,
    (CapacityUpper.lower_grows U).eventually (eventually_ge_atTop K)] with N he h hv hn hb hwide hy
  intro hz m hm hle A ha r f a
  have hl := h.2.1
  have hll := h.2.2.1
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl' := zero_lt_one.trans_le hl
  have hll' := zero_lt_one.trans_le hll
  have hge := zero_lt_one.trans_le (f.one N)
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (one_le_pow₀ hz).trans hv.2.1
  have hy' := (price hU hl hN.le).1
  have hcut := wide_cut hU hl (level_power h.1) hb
  have h₁ : (m:ℝ) ≤ lower U N := (show (m:ℝ) ≤ (level N:ℝ)^3 by exact_mod_cast hle).trans
    ((pow_le_pow_right₀ hx (by decide : 3 ≤ 4)).trans hcut)
  have h₂ : ((levelZ N ^ 2:ℕ):ℝ) ≤ lower U N :=
    (Nat.cast_le.mpr hv.2.1).trans ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans hcut)
  have h₃ := FreeRows.sum_rows r hm h₁ h₂ (h₁.trans hy') hl hwide ha (a.kern hz)
    (by positivity : (0:ℝ) ≤ 2097152 * f.cost N / (Real.log N)^2) (he.2 hz f a)
  have hw := (hband _ hy _ hy').2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower U N) (Real.sqrt N) ≤
      (2*U+12) * Real.log (Real.log N) := by linarith
  refine h₃.trans (add_le_add ?_ le_rfl)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hweight
    (by positivity)) (Nat.cast_nonneg _)).trans_eq ?_
  unfold U charge coeff base
  ring

theorem split {z m : ℕ} (hz : 1 ≤ z) {f : ℕ → Rule} (a : ∀ r, Model z (f r))
    (R S : Finset ℕ) :
    (∑ n ∈ FreeTransfer.selected m R S, weight hz m a n) =
      ∑ r ∈ R, ∑ n ∈ S, FreeRows.rowWeight r m ((a r).kern hz) n := by
  rw [sum_comm (s:=R),FreeTransfer.selected,sum_filter]
  apply sum_congr rfl
  intro n _
  simp [FreeRows.rowWeight,weight]

theorem main {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ hz : 1 ≤ levelZ N, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ A : Finset ℕ, (∀ n ∈ A, n < N) → ∀ R ⊆ range m,
    ∀ f : ℕ → Rule, ∀ a : ∀ r, Model (levelZ N) (f r),
    (∑ n ∈ FreeTransfer.selected m R (core (C+264) N A), weight hz m a n) ≤
      (∑ r ∈ R, charge C N m (f r)) + unitError N := by
  filter_upwards [per_row hc,ClassParameters.levels,ProfileSquares.asymptotics] with N hw hv h
  intro hz m hm hm' A ha R hR f a
  rw [split]
  refine (sum_le_sum (s:=R) (fun r _ => hw hz m hm hm' A ha r (f r) (a r))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hr := card_le_card hR
  rw [card_range] at hr
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr)
    (by positivity)).trans (overhead h.1 h.2.1 hm' hv.2.1 hv.2.2.1))

def loss (N : ℕ) := 11*(N:ℝ)/(log N)^4

theorem loss_bound {N : ℕ} (hl : 1 ≤ log N) :
    9 * unitError N + 2*(N:ℝ)/(log N)^4 ≤ loss N := by
  have := zero_lt_one.trans_le hl
  unfold loss unitError
  field_simp
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) N)]

theorem combined {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ hz : 1 ≤ levelZ N, ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 3 →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ R ⊆ range m, ∀ f : ℕ → Rule, ∀ a : ∀ r, Model (levelZ N) (f r),
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A →
    (∑ n ∈ FreeTransfer.selected m R S, weight hz m a n) ≤
      (∑ r ∈ R, charge C N m (f r)) + loss N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [main hc,ClassParameters.levels,ProfileSquares.asymptotics,
    hg.eventually (eventually_ge_atTop ((2:ℝ)^33)),scale_bound (C+264),payment hc]
    with N hmain hv h hl hb hpay
  intro hz m hm hm' D A hs ht R hR f a S hS
  let F := weight hz m a
  let B := core (C+264) N A
  let V := FreeTransfer.selected m R
  have h₁ := hmain hz m hm hm' A (fun n hn => (hs.2.1 n hn).2.1) R hR f a
  have h₂ := FreeTail.tail hc h.1 hl hb hs ht hz hv.2.1 hm hm' a
  have h₃ := FreeTransfer.transfer hz m a R hc h.1 h.2.1 hs ht hm hm' hv.2.1
  have h₄ : (∑ n ∈ V A, F n) ≤ (∑ n ∈ A \ B, F n) + ∑ n ∈ V B, F n := by
    have hsub : B ⊆ A := fun _ hn => (mem_core.mp hn).1
    have hs' : V B ⊆ V A := filter_subset_filter _ hsub
    have ho : V A \ V B ⊆ A \ B := by
      intro n hn
      obtain ⟨ha,hb'⟩ := mem_sdiff.mp hn
      obtain ⟨ha,hr⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨ha,fun h' => hb' (mem_filter.mpr ⟨h',hr⟩)⟩
    rw [← sum_sdiff hs']
    exact add_le_add (sum_le_sum_of_subset_of_nonneg ho (fun n _ _ => nonneg hz m a n)) le_rfl
  have h₅ : 4 * (level N:ℝ)^4 * (tolerance C N + 1) ≤ 8 * unitError N := by
    linarith only [hpay.1]
  have hp : 0 ≤ unitError N := by
    have := Real.log_natCast_nonneg N
    unfold unitError
    positivity
  have h₆ := loss_bound h.2.1
  rcases hS with hS|hS
  · refine (sum_le_sum_of_subset_of_nonneg (show V S ⊆ V D from filter_subset_filter _ hS)
      (fun n _ _ => nonneg hz m a n)).trans ?_
    unfold V F B at *
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  · refine (sum_le_sum_of_subset_of_nonneg (show V S ⊆ V A from filter_subset_filter _ hS)
      (fun n _ _ => nonneg hz m a n)).trans ?_
    unfold V F B at *
    linarith only [h₁,h₂,h₄,h₆,hp]

end
end FreeMain
