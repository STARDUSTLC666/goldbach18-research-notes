import GoldbachArcUpper

/-!
# The unconditional large-prime estimate in the U4 interval
-/

namespace ArcBand
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcUpper ArcBudget ArcDisk OrbitSieve MaskCapacity OrbitBand OrbitSquare

def width (N : ℕ) := log (log N) / log N

theorem odd :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, band N (log (log N)) q → Odd q ∧ q ≤ N := by
  filter_upwards [eventually_ge_atTop 4] with N hn
  intro q hb
  have he : (2:ℝ) ≤ sqrt N :=
    (le_sqrt (by norm_num) (Nat.cast_nonneg N)).mpr (by norm_num;exact_mod_cast hn)
  have hh : 2 < q := by exact_mod_cast he.trans_lt hb.2.1
  exact ⟨hb.1.odd_of_ne_two (Ne.symm hh.ne),Nat.cast_le.mp hb.2.2.1⟩

theorem shrinking {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (∃ q : ℕ, band N (log (log N)) q) ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ M : ℝ, 0 ≤ M →
      localEnergy q D A z (M*width N) ≤ (ArcUpper.price C + 16*M*kappa C)*N*base N := by
  filter_upwards [odd,OrbitBand.fine,ArcUpper.target hc,ProfileSquares.asymptotics]
    with N ho hf h hn
  refine ⟨hf,?_⟩
  intro D A hs ht q hz hb z hZ M hM
  obtain ⟨hq,hq'⟩ := ho q hb
  have hl := zero_lt_one.trans_le hn.2.1
  have hw := Real.log_nonneg hn.2.1
  apply h D A hs ht q hz hq' hq z hZ _ M (mul_nonneg hM (div_nonneg hw hl.le))
  have he : M*width N*q*log N = M*((q:ℝ)*log (log N)) := by
    unfold width
    field_simp
  exact he.trans_le (mul_le_mul_of_nonneg_left hb.2.2.2.2 hM)

theorem recovery {C : ℝ} (hc : 0 ≤ C) {δ : ℝ} (hd : 0 < δ)
    {H : ℕ} (hH : 8 ≤ (H:ℝ)*δ^2) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q →
      ∀ z : ℂ, ‖z‖ = 1 →
      unweighted q D A ≤ 2*H * (localEnergy q D A z δ + factor C*N*base N) := by
  filter_upwards [ArcMatrix.estimate hc,ArcLength.fixed H] with N h hl
  intro D A hs ht q hz hq ho z hZ
  have hp : (0:ℝ) < H := by
    by_contra! he
    have := mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg δ)
    linarith only [this,hH]
  have h₁ := (abs_le.mp (h D A hs ht q hz hq ho H hl z hZ)).1
  have h₂ := ArcDisk.reverse ho D A hZ hd hH
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁,h₂]

end
end ArcBand
