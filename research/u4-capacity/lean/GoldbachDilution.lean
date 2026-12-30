import GoldbachCriterion

/-!
# Thin both sampling weights by the same factor
-/

namespace Dilution
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests LocalStrip
  RestrictedStock NarrowLayers FineScale PairedBound CharacterTransfer ResidueSwap
  SwapAveraging SemiprimeReduction ShortStock LocalWeight SingleProgression
open scoped Classical
noncomputable section

def gain (N : ℕ) (ε : ℝ) := L N ^ slack (slack ε)
def ratio (N : ℕ) (ε : ℝ) := gain N ε / L N
def target (N : ℕ) (ε : ℝ) := ratio N ε * allowance N 0 (slack ε)

theorem calibration {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ratio N ε ∈ Set.Icc (0:ℝ) 1 ∧
      margin N ≤ target N ε ∧ 21*target N ε ≤ tolerance (1+ε) N := by
  have hs := (room hε).1
  have hh : slack (slack ε) + slack (slack ε) = slack ε := by
    change min (slack ε) 1 / 2 + min (slack ε) 1 / 2 = _
    rw [min_eq_left (room hε).2.1,add_halves]
  filter_upwards [rules 0 hε,grow.eventually (eventually_ge_atTop 12),
    grow₂.eventually (eventually_ge_atTop 1),slow hs 12] with N h hl he hb
  have hp : 0 < L N := by linarith
  have hg : 0 < gain N ε := by unfold gain; positivity
  have hv : gain N ε ≤ L N := (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L N)
    (room hs).2.1).trans_eq (rpow_one _)
  have heq : target N ε = root N * L N * L N^slack ε := by
    unfold target ratio allowance gain err
    norm_num
    rw [show L N ^ slack ε = L N^slack (slack ε) * L N^slack (slack ε) from
      by rw [← Real.rpow_add hp,hh]]
    field_simp
  refine ⟨⟨div_nonneg hg.le hp.le,(div_le_one hp).mpr hv⟩,?_,?_⟩
  · rw [heq]
    change 12*root N*L N ≤ _
    have ht : 12 ≤ L N^slack ε := by linarith
    linarith only [mul_le_mul_of_nonneg_left ht
      (mul_nonneg (show 0 ≤ root N from Real.sqrt_nonneg _) hp.le)]
  · apply le_of_mul_le_mul_left _ hp
    have ht := h.2.2.2
    rw [heq]
    unfold allowance err tolerance index at ht
    change L N * _ ≤ L N * (root N * L N^(1+ε))
    change 21 * (root N * L N^(2:ℕ)*L N^slack ε) ≤
      root N * L N^(((2:ℕ):ℝ)+ε) at ht
    rw [Real.rpow_add hp,Real.rpow_natCast] at ht
    rw [Real.rpow_add hp,Real.rpow_one]
    linarith only [ht]

theorem scale_close {A D : Finset ℕ} {u : ℕ → ℝ} {v R Q E : ℝ}
    (hr : 0 ≤ R) (h : close Q E A D u (fun n => u n*v)) :
    close Q (R*E) A D (fun n => R*u n) (fun n => R*u n*v) := by
  intro q _ χ hq
  have e (S : Finset ℕ) (f : ℕ → ℝ) :
      weighted χ S (fun n => R*f n) = (R:ℂ)*weighted χ S f := by
    unfold weighted
    rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    push_cast
    ring
  simp_rw [mul_assoc R]
  rw [e,e,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (h q χ hq) hr

theorem flexible {N : ℕ} {C H E : ℝ} {U : ℕ → Prop} {A D : Finset ℕ}
    {g : ℕ → Prop} {u : ℕ → ℝ} {v : ℝ}
    (hn : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (h : Supply N U E A D) (ha' : ∀ n ∈ A, productBox N n)
    (hd' : ∀ n ∈ D, primeBox N n)
    (hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hsupp : ∀ n : ℕ, 2*n ≤ N → u n ≠ 0 → ¬(N-n).Prime ∧ g n)
    (hclose : close (root N) (H) A D u (fun n => u n*v))
    (hr : ((representations N).card:ℝ) ≤ H)
    (hm : 6*H ≤ mass A u)
    (he : margin N ≤ H)
    (ht : 21*H ≤ tolerance C N) :
    ∃ S T, Shape N S T ∧ Tests C N S T ∧ placed N g S T ∧
      mass A u / 2 ≤ (S.card:ℝ) := by
  have hv' (n : ℕ) : u n*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu n).1 hv.1,(mul_le_of_le_one_right (hu n).1 hv.2).trans (hu n).2⟩
  have ha : A ⊆ range N := fun n h' => mem_range.mpr (by have := (h.products n h').2.1; omega)
  have hsafe (n : ℕ) (h' : n ∈ A) (h₀ : u n ≠ 0) : RoundRepair.safe N n := by
    obtain ⟨h₁,h₂,h₃⟩ := h.products n h'
    exact ⟨h₁,h₂,h₃,(hsupp n h₂.le h₀).1⟩
  obtain ⟨S,T,hs,hS,hR,hT,hy,hh⟩ := SupportRound.supported hn hl
    ha h.primes hu hv' hsafe he hr hm hclose
  refine ⟨S,T,hs,fun q _ χ hq => (hh q χ hq).trans ht,⟨hR,?_,?_⟩,hy⟩
  · intro n h'
    rcases mem_union.mp (hS h') with h'|h'
    · obtain ⟨hD,hw⟩ := mem_filter.mp h'
      exact Or.inr ⟨hd' n hD,hsupp n (hd' n hD).2 (left_ne_zero_of_mul hw)⟩
    exact Or.inl h'
  · intro n h'
    obtain ⟨hA,hw⟩ := mem_filter.mp (hT h')
    exact ⟨ha' n hA,hsupp n (h.products n hA).2.1.le hw⟩

end
end Dilution
