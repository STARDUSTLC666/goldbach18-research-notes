import GoldbachArcRemaining

/-!
# Counting odd characters independently of the swap
-/

namespace ArcFlat
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSquare OrbitOdd ArcDisk ArcBudget ProfileDivisors
variable {q m : ℕ} [NeZero q]

theorem kernel_eq (q m : ℕ) [NeZero q] :
    corr q m ∅ {1} = OrbitOdd.kernel q 1 m := by
  simp [corr,OrbitOdd.kernel,test]

theorem count (hq : 2 < q) :
    unweighted q ∅ {1} = (q.totient:ℝ) := by
  have hh := kernel_eq q 1
  rw [OrbitOdd.formula (Nat.coprime_one_left q)] at hh
  have hn : ¬ q ∣ 1+1 := Nat.not_dvd_of_pos_of_lt (by decide) hq
  have he : ((unweighted q ∅ {1}):ℂ) = (q.totient:ℂ) := by
    simpa [corr,unweighted,Nat.ModEq.refl,hn] using hh
  exact_mod_cast he

theorem size (q : ℕ) [NeZero q] (z : ℂ) (δ : ℝ) :
    localEnergy q ∅ {1} z δ = 2*((disk q z δ).card:ℝ) := by
  simp [localEnergy,mass,test,mul_comm]

theorem zero (hm : 1 < m) (hq : m+1 < q) :
    corr q m ∅ {1} = 0 := by
  have hn : ¬ q ∣ 1+m := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have he : ¬ 1 ≡ m [MOD q] :=
    fun h => hm.ne (h.eq_of_lt_of_lt (by omega) (by omega))
  rw [kernel_eq,OrbitOdd.formula (Nat.coprime_one_left q),ite_eq_right he,
    ite_eq_right hn,sub_zero]

theorem powers {N : ℕ} (hn : 1 ≤ N) (hq : sqrt N < q) (j : ℕ)
    (hp : 2^j ≤ level N ^ 3) (hj : 1 ≤ j) :
    ‖corr q (2^j) ∅ {1}‖ ≤ 0 := by
  have hh : level N ^ 8 < q := by exact_mod_cast (level_power hn).trans_lt hq
  have hm : 1 < (2:ℕ)^j := one_lt_pow₀ (by decide) (Nat.ne_of_gt hj)
  have hl : 2 ≤ level N := by
    by_contra! he
    have ha := Nat.pow_le_pow_left (show level N ≤ 1 by omega) 3
    exact (not_le.mpr hm) (hp.trans (ha.trans (by decide)))
  have h₁ : (level N)^3 * 2 ≤ (level N)^8 := by
    calc
      _ ≤ (level N)^3 * (level N)^5 := Nat.mul_le_mul_left _
        (hl.trans (le_self_pow₀ (show 1 ≤ level N by omega) (by decide)))
      _ = _ := by rw [← pow_add]
  rw [zero hm (by omega : 2^j+1 < q),norm_zero]

theorem exact_total {N H : ℕ} (hn : 1 ≤ N) (hq : sqrt N < q) (ho : Odd q)
    {z : ℂ} (hz : ‖z‖ = 1) (hw : ∀ j ∈ range H, 2^j ≤ level N ^ 3) :
    ArcGram.total q ∅ {1} z H = (H:ℝ) * unweighted q ∅ {1} := by
  rw [ArcGram.expand,← sub_eq_zero,← abs_eq_zero]
  refine le_antisymm ?_ (abs_nonneg _)
  have he : ∀ i ∈ range H, ∀ j ∈ range H, i ≠ j →
      |ArcGram.cell q ∅ {1} z i j| ≤ 0 := by
    intro i hi j hj hne
    have ha (a b : ℕ) (hg : b ∈ range H) (hl : a < b) :
        |ArcGram.cell q ∅ {1} z a b| ≤ 0 :=
      (ArcGram.upper ho ∅ {1} hz hl.le).trans (powers hn hq _
        (hw _ (mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp hg)))) (Nat.sub_pos_of_lt hl))
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact ha i j hj hl
    rw [ArcGram.symmetric]
    exact ha j i hi hl
  simpa only [mul_zero] using ArcMatrix.error_bound le_rfl
    (ArcGram.diagonal ho ∅ {1} hz) he

end
end ArcFlat
