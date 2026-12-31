import GoldbachDeficitRow

/-!
# A single exceptional set covers both columns and every base progression
-/

namespace DeficitClean
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductException PairedAsymptotic
open MarkedUniform (levelZ)

def omitted (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  exceptional C N A ∪ Icc 1 (levelZ N) ∪ RowRare.outside C N A

theorem size {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((omitted C N A).card:ℝ) ≤ 5 * SliceTail.err N := by
  filter_upwards [ProductException.size hc,ClassParameters.levels,ProfileSquares.asymptotics,
    scale_bound (C+264), SliceTail.overhead hc] with N he hv hn hs ho
  intro D A h ht
  have hl := hn.2.1
  have hp := zero_lt_one.trans_le hl
  have h₁ := (he D A h ht).trans (show unitError N ≤ SliceTail.err N from
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ hl (show 4 ≤ 5 by decide)))
  have h₂ : (levelZ N:ℝ) ≤ 2 * SliceTail.err N := by
    have hx : levelZ N ≤ level N := (le_self_pow₀ hv.1 (by decide : 2 ≠ 0)).trans hv.2.1
    have hx' : (1:ℝ) ≤ level N := by exact_mod_cast hv.1.trans hx
    have hT : 0 ≤ tolerance C N := by unfold tolerance; positivity
    exact (Nat.cast_le.mpr hx).trans (((le_self_pow₀ hx' (by decide : 6 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ tolerance C N+1))).trans ho)
  have h₃ : ((RowRare.outside C N A).card:ℝ) ≤ 2 * SliceTail.err N := by
    refine (RowRare.size hc hn.1 hl h ht hs).trans ?_
    rw [SliceTail.err,← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (show 4 ≤ 268 by decide))
  have h₄ := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (exceptional C N A) (Icc 1 (levelZ N)))
  have h₅ := Nat.cast_le (α:=ℝ) |>.mpr
    (card_union_le (exceptional C N A ∪ Icc 1 (levelZ N)) (RowRare.outside C N A))
  rw [Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_add] at h₄
  rw [Nat.cast_add] at h₅
  unfold omitted
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem rough {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
      FreeCoverage.rough (levelZ N) (U \ omitted C N A) := by
  filter_upwards [ProductCosts.main hc,ClassParameters.levels] with N h hv
  intro D A hs U hU n hn p hp hd
  obtain ⟨hn,hout⟩ := mem_sdiff.mp hn
  obtain ⟨hp',hp⟩ := Nat.mem_primesLE.mp hp
  rcases hU with hU|hU
  · have hq := (hs.1 n (hU hn)).1
    have he := (hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
    exact hout (mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨hq.pos,he ▸ hp'⟩)))
  have hmem : n ∈ core (C+264) N A := by
    by_contra hu
    exact hout (mem_union_right _ (mem_sdiff.mpr ⟨hU hn,hu⟩))
  obtain ⟨r,s,hr,hs',hrs,he,hl,_⟩ := (mem_core.mp hmem).2
  have hx : levelZ N ≤ level N := (le_self_pow₀ hv.1 (by decide : 2 ≠ 0)).trans hv.2.1
  have hx' : (1:ℝ) ≤ level N := by exact_mod_cast hv.1.trans hx
  have hlt : p < r := Nat.cast_lt (α:=ℝ) |>.mp (((Nat.cast_le.mpr (hp'.trans hx)).trans
    ((le_self_pow₀ hx' (by decide : 4 ≠ 0)).trans h.1)).trans_lt hl)
  rw [← he] at hd
  rcases hp.dvd_mul.mp hd with he|he
  · exact hlt.ne ((hr.eq_one_or_self_of_dvd p he).resolve_left hp.ne_one)
  exact (hlt.trans_le hrs).ne ((hs'.eq_one_or_self_of_dvd p he).resolve_left hp.ne_one)

end
end DeficitClean
