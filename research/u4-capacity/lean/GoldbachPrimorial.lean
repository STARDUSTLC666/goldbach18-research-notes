import GoldbachEndpoint

/-!
# Small prime divisors forced by the endpoint capacity
-/

namespace ExactRoot
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests
  RestrictedStock FineScale PairedBound CharacterTransfer ResidueSwap SmoothStock
  SwapAveraging SemiprimeReduction ShortStock LocalWeight TwistBoost SingleProgression
  SmoothTransfer SmoothWindow LaneBound MaskCapacity FixedCapacity PairedAsymptotic PrimeFamilies
open scoped Classical
noncomputable section

def allModuli : ℕ → ℕ → Prop := fun _ _ => True

theorem small (k : ℕ) (h : Capacity 0 (family allModuli)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      ∀ p : ℕ, p.Prime → K*p*ell N^2 ≤ L N →
        p ∣ N ∨ Far N k (multiple N p) := by
  obtain ⟨B,hB,hh⟩ := ExactRoot.necessary k h
  refine ⟨B+1,by linarith,?_⟩
  filter_upwards [hh,grow.eventually (eventually_ge_atTop 1),
    grow₂.eventually (eventually_ge_atTop 1)] with N hn hl he
  intro hv hm p hp hs
  refine or_iff_not_imp_left.mpr fun hd => by_contradiction fun hz => ?_
  have hp₁ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have he' : 1 ≤ ell N^2 := one_le_pow₀ he
  have hu : (p:ℝ) ≤ L N :=
    (le_mul_of_one_le_left hp₁.le (by linarith : 1 ≤ B+1)).trans
      ((le_mul_of_one_le_right (by positivity) he').trans hs)
  have hv' : legal N p := ⟨hp.two_le,(hp.coprime_iff_not_dvd.mpr hd).symm,
    hu.trans (le_self_pow₀ hl (by decide))⟩
  have hl' := hn hv hm p hv' trivial hz
  have ht : (p.totient:ℝ) ≤ p := by exact_mod_cast Nat.totient_le p
  linarith only [hl',hs,mul_le_mul_of_nonneg_left ht (show 0 ≤ B*ell N^2 by positivity),
    mul_pos hp₁ (zero_lt_one.trans_le he')]

theorem primorial (h : Capacity 0 (family allModuli)) (hz : PsiWindow.PrimitiveLine) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      value (⌊L N/(K*ell N^2)⌋₊).primesLE ∣ N := by
  obtain ⟨K,hK,h⟩ := small 1 h
  refine ⟨K,hK,?_⟩
  filter_upwards [h,grow.eventually (eventually_ge_atTop 1),
    grow₂.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with N hh hl he hn
  intro hv hm
  have hp : 0 < K := by linarith
  refine (value_dvd (t:=N.primeFactors) ?_).trans (Nat.prod_primeFactors_dvd _)
  intro p h'
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp h'
  have h₃ := (le_div_iff₀ (by positivity : 0 < K*ell N^2)).mp
    ((Nat.cast_le (α:=ℝ) |>.mpr h₁).trans (Nat.floor_le
      (div_nonneg (by linarith : 0 ≤ L N) (by positivity))))
  exact Nat.mem_primeFactors.mpr ⟨h₂,(hh hv hm p h₂ (by linarith only [h₃])).resolve_right
    (SmoothWindow.excludes hz _ _ _),hn.ne'⟩

end
end ExactRoot
