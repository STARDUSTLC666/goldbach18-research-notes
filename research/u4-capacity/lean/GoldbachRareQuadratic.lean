import GoldbachRareSpectral

/-!
# Uniform quadratic error for the shifted convolution
-/

namespace RareQuadratic
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic
open scoped Classical Topology
noncomputable section

open PrimeFamilies PeriodBlocks RareExpansion RareSpectral BalanceMask

theorem deviation {N z : ℕ} {P : Finset ℕ} {Y : ℝ}
    (hg : good P) (hy : 3 ≤ Y) (hp : ∀ p ∈ P, Y ≤ p)
    (hq : ((z^2:ℕ):ℝ)^4 ≤ N) (f : ℕ → ℝ) :
    |form N P z f - fourier P z ∅ * (∑ n ∈ range N, f n)^2| ≤
      3/Y * (3 * N * ∑ n ∈ range N, (f n)^2) := by
  have hy' : 0 < Y := by linarith
  have hm : (∅ : Finset ℕ) ∈ P.powerset := mem_powerset.mpr (empty_subset _)
  let S := P.powerset.erase ∅
  let T := S.filter (fun B => value B ≤ z^2)
  have hi : T ⊆ S := filter_subset _ _
  have hs : S ⊆ P.powerset := erase_subset _ _
  have hj : T.image value ⊆ PeriodEnergy.family (z^2) := by
    intro d hd
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨(hg.sub (mem_powerset.mp (hs (hi hb)))).pos,(mem_filter.mp hb).2⟩
  have hs' : ∑ B ∈ T, fourier P z B * energy N f (value B) =
      ∑ B ∈ S, fourier P z B * energy N f (value B) := by
    refine sum_subset hi fun B hb ht => ?_
    have hx : z^2 < value B := lt_of_not_ge fun e => ht (mem_filter.mpr ⟨hb,e⟩)
    rw [support hg _ (mem_powerset.mp (hs hb)) hx,zero_mul]
  rw [diagonal hg,← add_sum_erase _ _ hm,constant_energy,add_sub_cancel_left,← hs']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : ∑ B ∈ T, energy N f (value B) ≤ 3 * N * ∑ n ∈ range N, (f n)^2 := by
    refine le_trans ?_ (PeriodMax.dual hq f)
    have hu := sum_le_sum_of_subset_of_nonneg (f:=energy N f) hj
      (fun d _ _ => PeriodEnergy.pos N f d)
    rw [sum_image ((RareKernel.unique hg).mono (show (T : Set (Finset ℕ)) ⊆ P.powerset from hi.trans hs))] at hu
    exact hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 3/Y))
  rw [mul_sum]
  apply sum_le_sum
  intro B hb
  rw [abs_mul,abs_of_nonneg (PeriodEnergy.pos N f _)]
  exact mul_le_mul_of_nonneg_right (high_bound hg hy hp (mem_powerset.mp (hs (hi hb)))
    (mem_erase.mp (hi hb)).1 _) (PeriodEnergy.pos N f _)

end
end RareQuadratic
