import GoldbachPolarCoarse

/-!
# Uniform rounding error below the square-root scale
-/

namespace PolarFine
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarBridge

def loss (N K : ℕ) := 22 * sqrt (log N * ((K:ℝ)+256*log N))

variable {N K : ℕ} {C ε : ℝ} {D : Finset ℕ}

theorem optimize (hl : 0 < log N) (K : ℕ) :
    ∃ l : ℝ, 0 < l ∧ 16*l ≤ 1 ∧ err l N K ≤ loss N K := by
  let B := (K:ℝ) + 256*log N
  have hb : 0 < B := by unfold B; positivity
  let l := sqrt (log N / B)
  have hp : 0 < l := by unfold l; positivity
  have he : l^2 = log N / B := sq_sqrt (by positivity)
  have h₁ : 16*l ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,he,← mul_div_assoc,div_le_iff₀ hb]
    unfold B
    linarith only [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨l,hp,h₁,?_⟩
  have h₂ : sqrt (log N * B) * l = log N := by
    rw [show l = sqrt (log N / B) from rfl,← Real.sqrt_mul (by positivity),
      show log N * B * (log N / B) = (log N)^2 by field_simp,Real.sqrt_sq hl.le]
  have h₃ : l^2*K ≤ log N := by
    rw [he,div_mul_eq_mul_div,div_le_iff₀ hb]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hl.le
  rw [err,div_le_iff₀ hp]
  change _ ≤ 22 * sqrt (log N * B) * l
  rw [mul_assoc 22,h₂]
  linarith only [h₃]

theorem small (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, ready N D →
      Fractional N D (tolerance C N) → loss N D.card ≤ ε * sqrt N := by
  let H := PolarCoarse.factor C
  have hp : 0 < H := by unfold H PolarCoarse.factor;positivity
  filter_upwards [PolarCoarse.budget hc,ProfileSquares.asymptotics,RareCut.slow 3 256,
    TwistLevels.logpower 1 (22^2*(H+1)/ε^2)] with N hb hn hs ht
  intro D hd hf
  have hl := zero_lt_one.trans_le hn.2.1
  have hu := hn.2.2.1
  have hy : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  have hz : sqrt N ≤ (N:ℝ) := by
    rw [sqrt_le_iff];exact ⟨by positivity,by nlinarith⟩
  have h₁ : 256*log N ≤ FanScale.V N := by
    unfold FanScale.V FanScale.J
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (show 256*log N*log N^2 = 256*log N^3 by ring).le.trans
      ((hs.trans hz).trans (le_mul_of_one_le_left (by positivity) hu))
  change 22^2*(H+1)/ε^2 * log (log N)^1 ≤ log N at ht
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at ht
  have h₂ : (D.card:ℝ) + 256*log N ≤ (H+1)*FanScale.V N := by
    rw [add_mul,one_mul]
    exact add_le_add (hb D hd hf) h₁
  apply le_of_sq_le_sq _ (by positivity)
  rw [loss,mul_pow,sq_sqrt (by positivity),mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hl.le)
    (sq_nonneg 22)).trans ?_
  unfold FanScale.V FanScale.J
  field_simp
  linarith only [ht]

theorem realize (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, ready N D →
      Fractional N D (tolerance C N) →
      ∃ A, Shape N D A ∧ ∀ z ∈ bank N,
        ‖total A z - total D z‖ ≤ tolerance C N + ε*sqrt N := by
  filter_upwards [small hc he,ProfileSquares.asymptotics,eventually_ge_atTop 2] with N h hn hs
  intro D hd hf
  obtain ⟨l,hl,hp,hr⟩ := optimize (zero_lt_one.trans_le hn.2.1) D.card
  obtain ⟨A,ha,hh⟩ := PolarBridge.round hs hl hp hd hf
  exact ⟨A,ha,fun z hz => (hh z hz).trans (add_le_add le_rfl (hr.trans (h D hd hf)))⟩

end
end PolarFine
