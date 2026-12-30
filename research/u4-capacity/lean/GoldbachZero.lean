import GoldbachStrip
import Conjectures.Goldbach.JointThetaVariance.CharacterSumsUnderGRH

/-!
# A localized zero alternative for the published U4

The explicit formula, weighted zero counts and conductor facts are imported
from the pinned Goldbach project. The zero alternative uses no GRH assumption.
-/

namespace U4Zero
open Finset Real Filter TwistLevels PairedBound LoadAlternative
  SemiprimeReduction PsiBlock PsiWindow
open LixiangAnalyticNumberTheory.DirichletLFunctions
  LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ComplexConjugate
noncomputable section

variable {N a q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem right (hl : 1 ≤ L N) (hf : ¬ Far N a)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) (hu : (q:ℝ) ≤ NarrowTest.bound N)
    {z : ℂ} (hz : z ∈ CriticalStripZerosL χ) (ht : |z.im| ≤ √N / L N^a) :
    (z.re-1/2)*L N ≤ (a:ℝ)*ell N := by
  by_contra! he
  have hh : 1/2 < z.re := by
    by_contra! hn
    exact he.not_ge ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (zero_le_one.trans hl)).trans
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hl)))
  exact hf ⟨q,inferInstance,hq,hu,χ,hχ,isPrimitive_ne_one hχ (by omega),z,
    hz.2.2,hh,hz.2.1,ht,he⟩

theorem both (hl : 1 ≤ L N) (hf : ¬ Far N a)
    (hχ : χ ≠ 1) (hq : (q:ℝ) ≤ NarrowTest.bound N)
    {z : ℂ} (hz : z ∈ CriticalStripZerosL χ) (ht : |z.im| ≤ √N / L N^a) :
    (z.re-1/2)*L N ≤ (a:ℝ)*ell N ∧ (1-z.re-1/2)*L N ≤ (a:ℝ)*ell N := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := three_le_conductor_of_ne_one hχ
  have hu : (χ.conductor:ℝ) ≤ NarrowTest.bound N :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level)).trans hq
  have he := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level
    χ.primitiveCharacter hz.1 hz.2.1).1
  rw [χ.changeLevel_primitiveCharacter] at he
  have hp : z ∈ CriticalStripZerosL χ.primitiveCharacter := ⟨hz.1,hz.2.1,he.mp hz.2.2⟩
  have hm := χ.primitiveCharacter_isPrimitive
  have hr := (criticalStripZerosL_one_sub_conj_iff hm (by omega) z).mpr hp
  refine ⟨right hl hf hm hd hu hp ht,?_⟩
  simpa only [Complex.sub_re,Complex.one_re,Complex.conj_re] using
    right hl hf hm hd hu hr (by simpa using ht)

theorem zeros (hl : 1 ≤ L N) (hf : ¬ Far N a)
    (hχ : χ ≠ 1) (hq : (q:ℝ) ≤ NarrowTest.bound N)
    {x : ℝ} (hx : 4 ≤ x) (hu : x ≤ N) (hr : L N^a ≤ √x) :
    ‖characterPerronZeroSum χ x (√x / L N^a)‖ ≤
      4608*jensenUnitZeroDensityConst*(L N^a)*√x*(1+log ((q:ℝ)*x))^2 := by
  have hx' : 1 ≤ x := by linarith
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ha : 1 ≤ L N ^ a := one_le_pow₀ hl
  obtain ⟨ht,hb,_⟩ := PsiWindow.height hx ha hr
  refine sum_bound hx hq' ht hb ha jensenUnitZeroDensityConst_pos
    (characterStripZeros χ (√x / L N^a)) (characterZeroMultiplicity χ)
    (perronDifferenceWeight x) ?_ ?_ (sum_characterZeroMultiplicity_div_one_add_abs_im hχ ht)
  · intro z hz
    exact norm_perronDifferenceWeight_le_reflected hx' ((mem_characterStripZeros χ).mp hz).1
  intro z hz
  obtain ⟨hl',hu',h₁,h₂,hz'⟩ := (mem_characterStripZeros χ).mp hz
  have hh : |z.im| ≤ √N/L N^a := (abs_le.mpr ⟨h₁,h₂⟩).trans
    (div_le_div_of_nonneg_right (sqrt_le_sqrt hu) (zero_le_one.trans ha))
  have hm : z ∈ CriticalStripZerosL χ := ⟨hl',hu',hz'⟩
  obtain ⟨hp,hp'⟩ := both hl hf hχ hq hm hh
  exact ⟨strip_power hl hx' hu hp,strip_power hl hx' hu hp'⟩

theorem estimates :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 2 ≤ L M → ∀ b : ℕ, ¬ Far M b →
      ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), (d:ℝ) ≤ NarrowTest.bound M →
        ψ ≠ 1 → Through M (K * L M^b) ψ := by
  obtain ⟨C,hc,hexp⟩ := nonprincipal_psi_signed_explicit_at_height
  have hj := jensenUnitZeroDensityConst_pos
  refine ⟨cost C jensenUnitZeroDensityConst,cost_pos hc hj,?_⟩
  intro M hl b hf d _ ψ hd hψ x hx hu
  have hL : 1 ≤ L M := by linarith
  have hr : 1 ≤ L M^b := one_le_pow₀ hL
  rcases le_total (√x) (L M^b) with hs|hs
  · have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
    exact (norm_psiChar_le_const_mul_self (by linarith : 0 ≤ x) ψ).trans
      (PsiWindow.small hc hj hx hd' hs)
  obtain ⟨ht,_,ht',_⟩ := PsiWindow.height hx hr hs
  have he := hexp hψ (zero_lt_one.trans_le ht) ht' (by linarith : 1 ≤ x) le_rfl
  exact combine hr hx he (zeros hL hf hψ hd hx hu hs)

theorem link : Link := by
  obtain ⟨_,hk,hh⟩ := estimates
  exact of_estimates hk hh

theorem alternative (b : ℕ) (B : ℝ) :
    ∀ᶠ M : ℕ in atTop, ((representations M).card:ℝ) ≤ err M (2*b+19) →
      Far M b ∨ large M (2*b+20) B :=
  alternative_of link b B

theorem forced (h : Published) (b : ℕ) :
    ∀ᶠ M : ℕ in atTop, Even M → ((representations M).card:ℝ) ≤ err M (2*b+19) → Far M b :=
  forced_of link h b

theorem refutation (b : ℕ) (hf : ∃ᶠ M : ℕ in atTop,
    Even M ∧ ((representations M).card:ℝ) ≤ err M (2*b+19) ∧ ¬ Far M b) : ¬ Published :=
  refute_of link b hf

theorem from_grh (h : GeneralizedRiemannHypothesisProp) :
    ∃ K : ℝ, 0 < K ∧ PsiBlock.Estimate K :=
  nonprincipal_psi_character_of_grh h

theorem block_control (h : GeneralizedRiemannHypothesisProp) :
    ∀ᶠ M : ℕ in atTop, PrimeTest.Control M 2 := by
  obtain ⟨K,hk,hh⟩ := from_grh h
  exact PsiBlock.control hk hh

theorem small_error (h : GeneralizedRiemannHypothesisProp) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → 32*x ≤ M →
      ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), (d:ℝ) ≤ M → ψ ≠ 1 →
      ‖ResidueSwap.test ψ (PrimeTest.block x)‖ ≤ ε*√x*L M^2 := by
  obtain ⟨_,hk,hh⟩ := from_grh h
  exact PsiBlock.uniform hk hh hε

theorem abundance (h : Published) (hg : PrimitiveLine) : PrimeInverse.Abundance :=
  abundance_of link h hg

theorem asymptotic (h : Published) (hg : PrimitiveLine) :
    ∀ᶠ M : ℕ in atTop, Even M → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=M :=
  goldbach_of link h hg

theorem from_both (h : SemiprimeReduction.Published) (hg : GeneralizedRiemannHypothesisProp) :
    PrimeInverse.Abundance ∧
      ∀ᶠ M : ℕ in atTop, Even M → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=M := by
  have hp : PrimitiveLine := by
    intro _ _ ψ _ _ z hz hl hu
    exact hg ψ hz hl hu
  exact ⟨abundance h hp,asymptotic h hp⟩

end
end U4Zero
