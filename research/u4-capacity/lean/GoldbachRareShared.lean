import GoldbachRareStable
import GoldbachRareMean

/-!
# One exceptional set works for every admissible swap
-/

namespace RareShared
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open RareSurvivors RareStable RareMean RarePowers

def rich (N y : ℕ) (D : Finset ℕ) : Prop :=
  (N:ℝ)/32 < ((kept D y).card:ℝ) * (log N)^2

def holes (N : ℕ) (D : Finset ℕ) :=
  (Icc 1 N).filter fun y => Even y ∧ N ≤ 2*y ∧ ¬ rich N y D

theorem small (B : ℝ) : ∀ᶠ N : ℕ in atTop,
    2 * B * scale N * (log N)^2 ≤ N/32 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun N : ℕ => (log (log N))^2 / log N) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp hg
  have ht' := (tendsto_const_nhds (x:=2*B)).mul ht
  filter_upwards [ht'.eventually (gt_mem_nhds (by norm_num :
    2*B*0 < (1:ℝ)/32)),eventually_gt_atTop 1] with N h hn
  have hp := Real.log_pos (show (1:ℝ)<N by exact_mod_cast hn)
  change 2 * B * ((log (log N))^2 / log N) < 1/32 at h
  rw [scale]
  calc
    _ = 2 * B * ((log (log N))^2 / log N) * N := by field_simp
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) N)]

theorem local_bound {B : ℝ} {N y : ℕ} {D : Finset ℕ}
    (h : 2 * B * scale N * (log N)^2 ≤ N/32)
    (hy : y ∈ Icc 1 N) (he : Even y) (hm : N ≤ 2*y) (hw : y ∉ targets N)
    (hl : ((representations y).card:ℝ) ≤ (kept D y).card + 2 * B * scale N) :
    rich N y D := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
  have hr : (y:ℝ)/8 < ((representations y).card:ℝ) * (log y)^2 := by
    by_contra! h'
    exact hw (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,h₂⟩,he,h'⟩)
  have hp := Real.log_le_log (show (0:ℝ)<y by exact_mod_cast (show 0 < y from h₁))
    (Nat.cast_le (α:=ℝ) |>.mpr h₂)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hp 2)
    (Nat.cast_nonneg (α:=ℝ) (representations y).card)
  have hn : (N:ℝ) ≤ 2*y := by exact_mod_cast hm
  unfold rich
  linarith only [h,hr,hq,hn,mul_le_mul_of_nonneg_right hl (sq_nonneg (log N))]

theorem shared {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      holes N D ⊆ targets N := by
  filter_upwards [RareStable.stable hc,RareStable.uniform hc,small (limit C)] with N hs hu h
  intro D A hd ht y hy
  obtain ⟨hy,he,hm,hr⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hy
  by_contra h'
  apply hr
  apply local_bound h hy he hm h'
  linarith only [(hs D A hd ht _ h₁ he).1,hu _ h₁ h₂]

end
end RareShared
