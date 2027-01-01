import GoldbachTraceTail

/-!
# The only remaining parity imbalance at large conductors, under a local character estimate
-/

namespace TraceObstruction
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection TraceMangoldt TraceScale TraceTail TraceConductors

theorem total {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), PairFrequency.admissible C N →
      0 ≤ (TraceMangoldt.main N)^2 - bias N ∧
      (TraceMangoldt.main N)^2 - bias N ≤ B * budget N := by
  obtain ⟨B,hB,hh⟩ := loss hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with N h
  intro hz ha
  have he : (TraceMangoldt.main N)^2 - bias N = (N.totient:ℝ)*joint N := by
    unfold bias
    linarith only [balance (N:=N)]
  rw [he]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (joint_bounds N).1,h ha⟩

theorem near {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), PairFrequency.admissible C N →
      regular N → |(TraceMangoldt.main N)^2 - bulk N| ≤ B * budget N := by
  obtain ⟨B,hB,hh⟩ := total hc
  refine ⟨B+1,by positivity,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh,eventually_gt_atTop 1,hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)] with N h hn hl he
  intro hz ha hr
  obtain ⟨h₁,h₂⟩ := h hz ha
  have h₃ := (TraceTail.small hn hr).trans (TraceScale.lower (N:=N) hl he).2
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (bias N) _).trans (add_le_add (by rwa [abs_of_nonneg h₁]) h₃)

theorem tension {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), PairFrequency.admissible C N →
      regular N → (1-δ)*(N:ℝ)^2 < bulk N := by
  obtain ⟨B,hB,hh⟩ := near hc
  let ε := min (δ/4) (1/4)
  have he : 0 < ε := lt_min (by positivity) (by norm_num)
  have hu : ε ≤ 1/4 := min_le_right _ _
  have hv : ε ≤ δ/4 := min_le_left _ _
  filter_upwards [hh,TraceScale.tiny (div_pos he hB),main_lower he,eventually_gt_atTop 0]
    with N h ht hm hn
  intro hz ha hr
  have h₁ := (le_abs_self _).trans (h hz ha hr)
  have h₂ := mul_le_mul_of_nonneg_left ht hB.le
  rw [← mul_assoc,mul_div_cancel₀ _ hB.ne'] at h₂
  have h₃ : 0 ≤ (1-ε)*(N:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have h₄ := pow_le_pow_left₀ h₃ hm 2
  have hp : 0 < (N:ℝ)^2 := by positivity
  linarith only [h₁,h₂,h₄,mul_lt_mul_of_pos_right (show 3*ε < δ by linarith) hp,
    mul_nonneg (sq_nonneg ε) hp.le]

theorem alternative {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), PairFrequency.admissible C N →
      (∃ χ ∈ low N, ceiling N < ‖PsiBlock.psi N χ‖) ∨ (1-δ)*(N:ℝ)^2 < bulk N := by
  filter_upwards [tension hc hd] with N h
  intro hz ha
  by_cases hr : regular N
  · exact Or.inr (h hz ha hr)
  unfold regular at hr
  push Not at hr
  exact Or.inl hr

end
end TraceObstruction
