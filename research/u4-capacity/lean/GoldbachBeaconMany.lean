import GoldbachBeaconNormal

/-!
# Unconditional positive proportion without an exceptional-set theorem
-/

namespace BeaconMany
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconNormal

def high (M : ℝ) (X : ℕ) := (Icc 1 X).filter fun N => M < BeaconBound.ratio N
def visible (C : ℝ) (a X : ℕ) := (Icc 1 X).filter fun N => Even N ∧ clear C a N

theorem sparse {M : ℝ} (hM : 0 < M) {X : ℕ} (hX : 1 ≤ X) :
    ((high M X).card:ℝ) ≤ 6*X/M := by
  have hs : high M X ⊆ Icc 1 X := filter_subset _ _
  have h : (∑ _n ∈ high M X, M) ≤ ∑ n ∈ Icc 1 X, LocalCapacity.factor n :=
    (sum_le_sum (s:=high M X) (g:=LocalCapacity.factor) (fun _ hn =>
      (mem_filter.mp hn).2.le)).trans (sum_le_sum_of_subset_of_nonneg hs
        (fun n _ _ => zero_le_one.trans (UniformPairs.factor_one n)))
  rw [sum_const,nsmul_eq_mul] at h
  exact (le_div_iff₀ hM).mpr (h.trans (LocalCapacity.mean_factor hX))

theorem large_size (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ N ∈ ManyTargets.large X, K ≤ N ∧ rich N := by
  filter_upwards [RareCut.slow 2 64,eventually_ge_atTop (K^2),eventually_gt_atTop 1]
    with X h hk hx
  intro N hn
  obtain ⟨hn,_,hu⟩ := mem_filter.mp hn
  obtain ⟨hl,hh⟩ := mem_Icc.mp hn
  have hrep : representations N ⊆ Icc 1 N := by
    intro n h'
    have hr := mem_Ioo.mp (mem_filter.mp (mem_filter.mp h').1).1
    exact mem_Icc.mpr ⟨hr.1.le,hr.2.le⟩
  have h₀ : ((representations N).card:ℝ) ≤ N := Nat.cast_le.mpr
    ((card_le_card hrep).trans (by simp))
  have hb : sqrt (X:ℝ) ≤ N := by
    by_contra! he
    have h₁ := mul_le_mul_of_nonneg_right (h₀.trans he.le) (sq_nonneg (log X))
    have h₂ := mul_le_mul_of_nonneg_left h (sqrt_nonneg X)
    have h₃ := Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) X)
    linarith only [hu,h₁,h₂,h₃]
  have hg := Real.log_le_log (by positivity) hb
  rw [Real.log_sqrt (Nat.cast_nonneg _)] at hg
  have hv : log X ≤ 2 * log N := by linarith only [hg]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hv 2)
    (Nat.cast_nonneg (α:=ℝ) (representations N).card)
  have hh' : (N:ℝ) ≤ 2*X := by exact_mod_cast hh
  exact ⟨Nat.cast_le (α:=ℝ) |>.mp
    ((Real.le_sqrt_of_sq_le (by exact_mod_cast hk)).trans hb),
    by unfold rich;linarith only [hu,ht,hh']⟩

theorem positive {C : ℝ} (hc : 0 ≤ C) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ X : ℕ in atTop, (X:ℝ)/20000000 ≤ (visible C a (2*X)).card := by
  obtain ⟨a,ha,h⟩ := sufficient hc 1000000000
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  refine ⟨a,ha,?_⟩
  filter_upwards [ManyTargets.many_large,large_size K,eventually_gt_atTop 0] with X hn hs hx
  have hi : ManyTargets.large X ⊆ visible C a (2*X) ∪ high 1000000000 (2*X) := by
    intro N hN
    obtain ⟨hl,hr⟩ := hs N hN
    obtain ⟨hm,he,_⟩ := mem_filter.mp hN
    rcases le_or_gt (BeaconBound.ratio N) 1000000000 with hu|hu
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,he,hK N hl he hu hr⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,hu⟩)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans (card_union_le _ _))
  have ht := sparse (by norm_num : (0:ℝ)<1000000000) (show 1 ≤ 2*X by omega)
  push_cast at ht hh
  linarith only [ht,hh,hn,Nat.cast_nonneg (α:=ℝ) X]

end
end BeaconMany
