import GoldbachThreshold

/-!
# Restrict the zero obstruction to a family closed under divisors

On the blocks used below log x is at least a quarter of log N.
Keeping the logarithm from summation by parts saves a full power of log N.
-/

namespace LocalStrip
open Finset Real Filter TwistLevels PairedBound LoadAlternative
  SemiprimeReduction PsiBlock PsiWindow PrimeTest CharacterTransfer PrimeBand ResidueSwap PrimeLayer SwapAveraging
open LixiangAnalyticNumberTheory.DirichletLFunctions
  LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ComplexConjugate
noncomputable section

def ClosedUnder (U : ℕ → Prop) := ∀ {q d : ℕ}, U q → d ∣ q → U d

def Cross (N a : ℕ) (U : ℕ → Prop) : Prop :=
  ∃ q : ℕ, ∃ _ : NeZero q, 3 ≤ q ∧ U q ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧
      ∃ z : ℂ, χ.LFunction z = 0 ∧ 1/2 < z.re ∧ z.re < 1 ∧
        |z.im| ≤ √N / L N^a ∧ (a:ℝ) * ell N < (z.re-1/2) * L N


theorem excludes (h : PrimitiveLine) (N a : ℕ) (U : ℕ → Prop) : ¬ Cross N a U := by
  rintro ⟨q,_,_,_,χ,hp,hχ,z,hz,hl,hu,_⟩
  exact hl.ne' (h χ hp hχ hz (by linarith) hu)

variable {N a q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {U : ℕ → Prop}

theorem right (hl : 1 ≤ L N) (hf : ¬ Cross N a U)
    (hχ : χ.IsPrimitive) (hq : 3 ≤ q) (hu : U q)
    {z : ℂ} (hz : z ∈ CriticalStripZerosL χ) (ht : |z.im| ≤ √N / L N^a) :
    (z.re-1/2)*L N ≤ (a:ℝ)*ell N := by
  by_contra! he
  have hh : 1/2 < z.re := by
    by_contra! hn
    exact he.not_ge ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (zero_le_one.trans hl)).trans
      (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hl)))
  exact hf ⟨q,inferInstance,hq,hu,χ,hχ,isPrimitive_ne_one hχ (by omega),z,
    hz.2.2,hh,hz.2.1,ht,he⟩

theorem both (down : ClosedUnder U) (hl : 1 ≤ L N) (hf : ¬ Cross N a U)
    (hχ : χ ≠ 1) (hq : U q)
    {z : ℂ} (hz : z ∈ CriticalStripZerosL χ) (ht : |z.im| ≤ √N / L N^a) :
    (z.re-1/2)*L N ≤ (a:ℝ)*ell N ∧ (1-z.re-1/2)*L N ≤ (a:ℝ)*ell N := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hd := three_le_conductor_of_ne_one hχ
  have hu := down hq χ.conductor_dvd_level
  have he := (LFunction_changeLevel_strip_zero_order χ.conductor_dvd_level
    χ.primitiveCharacter hz.1 hz.2.1).1
  rw [χ.changeLevel_primitiveCharacter] at he
  have hp : z ∈ CriticalStripZerosL χ.primitiveCharacter := ⟨hz.1,hz.2.1,he.mp hz.2.2⟩
  have hm := χ.primitiveCharacter_isPrimitive
  have hr := (criticalStripZerosL_one_sub_conj_iff hm (by omega) z).mpr hp
  refine ⟨right hl hf hm hd hu hp ht,?_⟩
  simpa only [Complex.sub_re,Complex.one_re,Complex.conj_re] using
    right hl hf hm hd hu hr (by simpa using ht)

theorem zeros (down : ClosedUnder U) (hl : 1 ≤ L N) (hf : ¬ Cross N a U)
    (hχ : χ ≠ 1) (hq : U q)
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
  obtain ⟨hp,hp'⟩ := both down hl hf hχ hq hm hh
  exact ⟨strip_power hl hx' hu hp,strip_power hl hx' hu hp'⟩

theorem estimates :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 2 ≤ L M → ∀ b : ℕ, ∀ U : ℕ → Prop, ClosedUnder U → ¬ Cross M b U →
      ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), U d →
        ψ ≠ 1 → Through M (K * L M^b) ψ := by
  obtain ⟨C,hc,hexp⟩ := nonprincipal_psi_signed_explicit_at_height
  have hj := jensenUnitZeroDensityConst_pos
  refine ⟨cost C jensenUnitZeroDensityConst,cost_pos hc hj,?_⟩
  intro M hl b U down hf d _ ψ hd hψ x hx hu
  have hL : 1 ≤ L M := by linarith
  have hr : 1 ≤ L M^b := one_le_pow₀ hL
  rcases le_total (√x) (L M^b) with hs|hs
  · have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
    exact (norm_psiChar_le_const_mul_self (by linarith : 0 ≤ x) ψ).trans
      (PsiWindow.small hc hj hx hd' hs)
  obtain ⟨ht,_,ht',_⟩ := PsiWindow.height hx hr hs
  have he := hexp hψ (zero_lt_one.trans_le ht) ht' (by linarith : 1 ≤ x) le_rfl
  exact combine hr hx he (zeros down hL hf hψ hd hx hu hs)


def Quiet (N a : ℕ) (U : ℕ → Prop) (K : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), U q → χ ≠ 1 →
    ∀ x : ℝ, 1 ≤ x → root N ≤ x^2 → 32*x ≤ N →
      ‖test χ (block x)‖ ≤ K * √x * L N^(a+1)

theorem recover {K : ℝ} (hk : 0 < K) (hl : 2 ≤ L N) (hr : 16 ≤ root N)
    (hU : ∀ q, U q → (q:ℝ) ≤ N)
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), U q → χ ≠ 1 →
      Through N (K * L N^a) χ) : Quiet N a U (8*(54*K+12)) := by
  intro q _ χ hu hχ x hx hsq hxN
  have h4 : 4 ≤ x := by nlinarith only [hr,hsq,hx]
  have hp : 0 < L N := by linarith
  have h1 : 1 ≤ L N^a := one_le_pow₀ (by linarith)
  have hlog : L N ≤ 4*log x := by
    have hh := log_le_log (by linarith : 0 < root N) hsq
    rw [root,Real.log_sqrt (Nat.cast_nonneg _),Real.log_pow] at hh
    norm_num at hh
    unfold L
    linarith
  have hw := unweight (by linarith : 1 < x)
    (by positivity : 0 ≤ (54*(K*L N^a)+12)*√x*(L N)^2) χ
    (fun _ hi hy => local_bound (by positivity) (h q χ hu hχ) (by linarith)
      (hU q hu) h4 hi hy hxN)
  apply le_of_mul_le_mul_left _ hp
  refine (mul_le_mul_of_nonneg_right hlog (norm_nonneg _)).trans ?_
  rw [mul_assoc,pow_succ]
  refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ √x*L N^2)]

theorem analytic :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ∀ U : ℕ → Prop,
      (∀ q, U q → (q:ℝ) ≤ N) → ClosedUnder U → ¬ Cross N a U → Quiet N a U K := by
  obtain ⟨K,hk,h⟩ := estimates
  refine ⟨8*(54*K+12),by linarith,?_⟩
  filter_upwards [grow.eventually (eventually_ge_atTop 2),roots.eventually
    (eventually_ge_atTop 16)] with N hl hr
  exact fun a U hu hd hf => recover hk hl hr hu (h N hl a U hd hf)

end
end LocalStrip
