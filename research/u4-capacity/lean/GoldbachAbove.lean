import GoldbachQuota

/-!
# A quantitative criterion for swaps with incomplete coverage
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent
open scoped Classical
noncomputable section

def factor (c : ℝ) := 320*coeff c+268

theorem factor_pos {c : ℝ} (hc : 0 ≤ c) : 0 < factor c := by
  have := coeff_pos hc
  unfold factor
  positivity

theorem loss_le {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    32*coeff c*(4*1+2*((2*k+1:ℕ):ℝ))+268 ≤ factor c*k := by
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₂ := mul_le_mul_of_nonneg_left h₁ (coeff_pos hc).le
  unfold factor
  push_cast
  linarith only [h₁,h₂]

theorem compare {c t : ℝ} {N : ℕ} {D A : Finset ℕ}
    (hl : 1 ≤ L N) (h : t ≤ c) (ht : Tests t N D A) : Tests c N D A := by
  intro q hq χ hv
  exact (ht q χ hv).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl h)
    (Real.sqrt_nonneg _))

theorem marginal {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests c N D A →
      ∀ (k : ℕ) (δ : ℝ), 1 ≤ k → lists k N δ D A →
        2*δ*D.card ≤ factor c*k*base N := by
  filter_upwards [pair hc,grow.eventually (eventually_ge_atTop 1)] with N h hl
  rintro he D A hs ht k δ hk ⟨P,Q,hp,hq,h₁,h₂,hd,ha⟩
  have hh := h he D A hs ht P Q hp hq 1 ((2*k+1:ℕ):ℝ) (by simpa using h₁) (by exact_mod_cast h₂)
  rw [← hs.2.2.1] at ha
  linarith only [hh,hd,ha,mul_le_mul_of_nonneg_right (loss_le hc hk) (base_nonneg hl)]

theorem above {c b : ℝ} (hc : 0 ≤ c) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests c N D A →
      ∀ (k : ℕ) (δ : ℝ), 1 ≤ k → lists k N δ D A → b*k ≤ ell N*δ →
        (D.card:ℝ) ≤ factor c/(2*b)*scale N := by
  filter_upwards [marginal hc,grow₂.eventually (eventually_gt_atTop 0)] with N h he'
  intro he D A hs ht k δ hk hl hg
  have h₁ := mul_le_mul_of_nonneg_left (h he D A hs ht k δ hk hl) he'.le
  have h₂ := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) D.card)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [← base_scale,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hk'
  change _ ≤ _ * (_ * (ell N * base N))
  linarith only [h₁,h₂]

theorem sufficient {C : ℕ → ℝ} {k : ℕ → ℕ} {δ : ℕ → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hu : ∀ᶠ N in atTop, C N ≤ c)
    (hk : allowed k) (hδ : separated k δ) : capacity C k δ := by
  obtain ⟨b,hb,h⟩ := hδ
  refine ⟨factor c/(2*b),div_pos (factor_pos hc) (by positivity),?_⟩
  filter_upwards [above hc hb,h,hu,hk,grow.eventually (eventually_ge_atTop 1)]
    with N h₁ h₂ h₃ h₄ h₅
  intro he D A hs ht hf hl
  exact h₁ he D A hs (compare h₅ h₃ ht) _ _ h₄.1 hl (h₂ he (blocked hs hf))

end
end PartialCover
