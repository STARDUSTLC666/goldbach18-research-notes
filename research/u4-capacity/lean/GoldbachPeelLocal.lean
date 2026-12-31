import GoldbachPeelWeighted

/-!
# No additive loss per choice after a single removal
-/

namespace PeelLocal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeTarget FreeSieve FreeMain FreeRows RowRare PairedAsymptotic
  DivisorMoments
open MarkedUniform (levelZ)

def clean (C : ℝ) (N : ℕ) (A S : Finset ℕ) :=
  S \ PeelTail.exceptional C N A

theorem through {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → ∀ d < N, d ∉ PeelTail.exceptional C N A →
    ∀ m ∈ mods N, tau m ≤ (log N)^22 → ∀ f : Rule,
      ((cell N m S (d % m) f).card:ℝ) ≤ charge C N m f + 10*SliceTail.err N/m := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [FreeTarget.energy,ClassParameters.levels,ProfileSquares.asymptotics,
    SliceTail.overhead hc,FreeMain.per_row hc,hg.eventually (eventually_ge_atTop ((2:ℝ)^33))]
      with N he hv h ho hw hg'
  intro D A hs ht S hS d hd hd' m hm hτ f
  have hz := hv.1
  have hx := (one_le_pow₀ hz).trans hv.2.1
  have hl := h.2.1
  let a := Classical.choice (realise he.1 f)
  let F := rowWeight (d % m) m (a.kern hz)
  let B := core (C+264) N A
  have hb : B ⊆ A := fun _ hn => (mem_core.mp hn).1
  have hm' := mem_Icc.mp hm
  have h₁ : ((cell N m S (d % m) f).card:ℝ) ≤
      (∑ n ∈ A, F n) + 4*(level N:ℝ)^4*(tolerance C N+1) := by
    refine (RowSieve.first hz a).trans ?_
    rcases hS with hS|hS
    · refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => nn _ _ _ _)).trans ?_
      exact sub_le_iff_le_add'.mp (RowBridge.transfer hc h.1 hl hz hv.2.1 hs ht hm (d % m) a)
    · have hpos : 0 ≤ tolerance C N := by
        have := zero_le_one.trans hl
        unfold tolerance
        positivity
      exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => nn _ _ _ _)).trans
        (le_add_of_nonneg_right (by positivity))
  have h₂ : (∑ n ∈ B, F n) ≤ charge C N m f + sqrt N*((levelZ N ^ 2:ℕ):ℝ)^4 :=
    hw hz m hm'.1 (hm'.2.trans (pow_le_pow_right₀ hx (by decide : 2 ≤ 3))) A
      (fun n hn => (hs.2.1 n hn).2.1) (d % m) f a
  have h₃ : (∑ n ∈ outside C N A, F n) + (∑ n ∈ B, F n) = ∑ n ∈ A, F n :=
    sum_sdiff hb
  have h₄ := PeelWeighted.tail hs hd hd' h.1 hg' hm'.1 hm'.2 hτ hz hv.2.1 a
  have ht₀ : 0 ≤ tolerance C N := by
    have := zero_le_one.trans hl
    unfold tolerance
    positivity
  have h₅ : (m:ℝ) * (4*(level N:ℝ)^4*(tolerance C N+1)) ≤ 8*SliceTail.err N := by
    have hh : (m:ℝ) ≤ (level N:ℝ)^2 := by exact_mod_cast hm'.2
    refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
    linarith only [ho]
  have h₆ := FreeMain.overhead h.1 hl
    (hm'.2.trans (pow_le_pow_right₀ hx (by decide : 2 ≤ 3))) hv.2.1 hv.2.2.1
  have h₇ : unitError N ≤ SliceTail.err N := by
    have := zero_lt_one.trans_le hl
    unfold unitError SliceTail.err
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hl (by decide))
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm'.1
  have h₈ := (le_div_iff₀' hm₀).mpr h₅
  have h₉ := (le_div_iff₀' hm₀).mpr (h₆.trans h₇)
  rw [mul_div_assoc] at h₈ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₈,h₉]

end
end PeelLocal
