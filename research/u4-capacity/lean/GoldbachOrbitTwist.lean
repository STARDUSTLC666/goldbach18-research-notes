import GoldbachOrbitPhase
import GoldbachOrbitTarget

/-!
# A uniform bound for every auxiliary modulus, independent of the twisting phases
-/

namespace OrbitTwist
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSieve OrbitPhase OrbitEuler MaskCapacity OrbitAverage

def error (C : ℝ) := 72*kappa C+1

theorem error_pos {C : ℝ} (hc : 0 ≤ C) : 0 < error C := by
  have := positive hc
  unfold error
  positivity

theorem centered {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), (q:ℝ) ≤ N → ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) →
      |mixed N q w D A - (q.totient:ℝ) * D.card| ≤ error C * (N:ℝ) * base N := by
  filter_upwards [pairs hc,ProfileSquares.asymptotics,spare,SignalReadout.small 4] with N h hn hh hk
  intro D A hs ht q hq hq' w hw
  have hp := h D A hs ht D (Or.inl (Subset.refl _)) q (NeZero.pos q)
  have hu := h D A hs ht A (Or.inr (Subset.refl _)) q (NeZero.pos q)
  have hl := zero_lt_one.trans_le hn.2.1
  have hd : (q.totient:ℝ) ≤ N := (Nat.cast_le.mpr (Nat.totient_le _)).trans hq'
  have hg : |(q.totient:ℝ) * (D ∩ eligible (original N) q).card - q.totient * (D.card:ℝ)| ≤
      (N:ℝ) * base N := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hd ((lost hs hq').trans (((le_div_iff₀ (pow_pos hl 4)).mpr hk).trans hh))
      (abs_nonneg _) (Nat.cast_nonneg _)
  refine (abs_sub_le _ _ _).trans ((add_le_add (both q hw hs) hg).trans ?_)
  unfold error
  linarith only [hp,hu]

theorem upper {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), (q:ℝ) ≤ N → (q.totient:ℝ)*log N ≤ N →
      ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) →
      |mixed N q w D A| ≤ (error C + kappa C) * (N:ℝ) * base N := by
  filter_upwards [centered hc,cardinal hc,ProfileSquares.asymptotics] with N h hk hn
  intro D A hs ht q hq hq' hu w hw
  have hh := abs_le.mp (h D A hs ht q hq hq' w hw)
  have hg := mul_nonneg (positive hc).le (base_nonneg hn.2.1)
  have hi := mul_le_mul_of_nonneg_left (hk D A hs ht) (Nat.cast_nonneg (α:=ℝ) q.totient)
  rw [abs_le]
  constructor <;> linarith only [hh,hi,mul_le_mul_of_nonneg_left hu hg,
    show 0 ≤ (q.totient:ℝ)*D.card by positivity]

end
end OrbitTwist
