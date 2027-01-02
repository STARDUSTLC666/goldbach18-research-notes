import GoldbachCensusBulk

/-!
# Uniform upper bound for a second rough summand without assuming character tests
-/

namespace CensusSieve
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScale CensusBulk FanPool FanScale
open FreeTarget FreeMain FreeTransfer ProfileDivisors ProfileTransfer MaskCapacity
open MarkedUniform (levelZ)

variable {N : ℕ} {C : ℝ}

theorem at_level (h : FanGlobal.Ready (a C) N) (hu : 1 ≤ N)
    (hc : 0 ≤ C) (hl : 1 ≤ levelZ N) (hz : levelZ N ^ 2 ≤ level N) :
    (levelZ N:ℝ) ≤ bottom C N := by
  have hq := (le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)).trans hz
  have ht : (1:ℝ) ≤ level N := by exact_mod_cast hl.trans hq
  have hx : 0 ≤ a C-4 := by unfold a;linarith
  exact (Nat.cast_le.mpr hq).trans ((le_self_pow₀ ht (by decide : (4:ℕ) ≠ 0)).trans
    (wide_cut hx h.2.2 (level_power hu) h.2.1))

theorem core_id (h : FanGlobal.Ready (a C) N) :
    SemiprimeReduction.core (C+264) N (large C N) = large C N := by
  rw [show C+264=a C-4 by unfold a;ring]
  ext x
  rw [mem_core]
  exact ⟨fun hx => hx.1,fun hx => ⟨hx,(mem_core.mp (contains h hx)).2⟩⟩

theorem raw (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ f : Rule,
      ((FreeSieve.kept N 1 (large C N) (range 1) (fun _ => f)).card:ℝ) ≤
        FreeMain.charge C N 1 f + unitError N := by
  filter_upwards [FreeTarget.energy,FreeMain.main hc,FanGlobal.ready (a C),
    ClassParameters.levels] with N he hw h hv
  intro f
  have hz : 1 ≤ levelZ N := hv.1
  have hL := (le_self_pow₀ hz (by decide : (2:ℕ) ≠ 0)).trans hv.2.1
  have h₁ : 1 ≤ level N ^ 3 := one_le_pow₀ (hz.trans hL)
  let m := fun _ : ℕ => Classical.choice (realise he.1 f)
  have ha : ∀ x ∈ large C N, x < N :=
    fun _ hx => (mem_Ioo.mp (mem_filter.mp (columns_sub _ _ hx)).1).2
  have H := hw hz 1 le_rfl h₁ (large C N) ha (range 1) (Subset.refl _) (fun _ => f) m
  rw [core_id h,sum_range_one] at H
  let S := FreeSieve.kept N 1 (large C N) (range 1) (fun _ => f)
  have hp : S ⊆ FreeTransfer.selected 1 (range 1) (large C N) :=
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have hs (x : ℕ) (hx : x ∈ S) : (1:ℝ) = FreeTransfer.weight hz 1 m x :=
    ((m (x % 1)).pass hz (mem_filter.mp hx).2.2).symm
  have ht := (sum_congr rfl hs).trans_le (sum_le_sum_of_subset_of_nonneg hp
    (fun n _ _ => FreeTransfer.nonneg hz 1 m n))
  rw [sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.trans H

theorem point (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ℕ, 1 ≤ y → y < 2*N → ∀ he : Even y,
      ((FreeSieve.kept N 1 (large C N) (range 1) (fun _ => EchoSieve.rule he)).card:ℝ) ≤
        48 * FreeMain.coeff C * scale N + unitError N := by
  filter_upwards [raw hc,EchoSieve.euler_bound,ProfileSquares.asymptotics] with N h he hn
  intro y hy hy' hh
  refine (h (EchoSieve.rule hh)).trans (add_le_add ?_ le_rfl)
  rw [FreeMain.charge,Nat.cast_one,div_one]
  refine (mul_le_mul_of_nonneg_left (he y hy hy' hh)
    (mul_nonneg (FreeMain.coeff_pos hc).le (base_nonneg hn.2.1))).trans_eq ?_
  rw [← base_scale]
  ring

end
end CensusSieve
