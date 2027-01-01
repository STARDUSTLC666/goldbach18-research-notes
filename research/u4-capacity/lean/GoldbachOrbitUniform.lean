import GoldbachOrbitAverage

/-!
# The mixed sum on any translated family up to an explicit uniform error
-/

namespace OrbitUniform
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSieve OrbitGroup OrbitAverage OrbitSum OrbitHigh OrbitEuler MaskCapacity ClassParameters

def width (N : ℕ) := P N * base N
def rate (C : ℝ) := 144*kappa C + 3

theorem width_bounds :
    ∀ᶠ N : ℕ in atTop, 0 ≤ width N ∧ width N ≤ 36 * scale N := by
  filter_upwards [ProfileSquares.asymptotics,OrbitEuler.absorb] with N hn hh
  have hp : (0:ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn.1)
  refine ⟨mul_nonneg (zero_le_one.trans (ClassParameters.one N)) (base_nonneg hn.2.1),?_⟩
  apply le_of_mul_le_mul_left _ hp
  rw [width,← mul_assoc,phi_mul hn.1]
  linarith only [hh]

theorem raw {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ m : ℕ, ∀ (_ : NeZero m), ∀ (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (b : Bool),
      |cut b (family hd ξ) D A - (m.totient:ℝ) * D.card| ≤ rate C * (N:ℝ) * base N := by
  filter_upwards [pairs hc,ProfileSquares.asymptotics,OrbitHigh.remove hc,spare,
    SignalReadout.small 4] with N h hn hu hh hk
  intro hz D A hs ht m hm hd ξ b
  have hm' : 1 ≤ m := NeZero.pos m
  have hp := h D A hs ht D (Or.inl (Subset.refl _)) m hm'
  have hq := h D A hs ht A (Or.inr (Subset.refl _)) m hm'
  have hl := zero_lt_one.trans_le hn.2.1
  have hf : (N.totient:ℝ) ≤ N := Nat.cast_le.mpr (Nat.totient_le _)
  have hd' : (m.totient:ℝ) ≤ N := (smaller hd ξ).trans hf
  have hg : |(m.totient:ℝ) * (D ∩ SignalPrime.primes N).card - m.totient * (D.card:ℝ)| ≤
      (N:ℝ) * base N := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hd' ((units hs).trans (((le_div_iff₀ (pow_pos hl 4)).mpr hk).trans hh))
      (abs_nonneg _) (Nat.cast_nonneg _)
  have hs' := hu hz D A hs ht b (family hd ξ)
  have hi := mul_le_mul hf hh (by positivity) (Nat.cast_nonneg _)
  have hc' := OrbitSum.two b hd ξ hs
  rw [abs_sub_comm] at hs'
  refine (abs_sub_le _ (total b (family hd ξ) D A) _).trans ?_
  refine (add_le_add hs' ((abs_sub_le _ _ _).trans (add_le_add hc' hg))).trans ?_
  unfold rate
  linarith only [hp,hq,hi]

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ m : ℕ, ∀ (_ : NeZero m), ∀ (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (b : Bool),
      |moment b (family hd ξ) D A - (m.totient:ℝ)*D.card / N.totient| ≤ rate C * width N := by
  filter_upwards [raw hc,ProfileSquares.asymptotics] with N h hn
  intro hz D A hs ht m hm hd ξ b
  have hp : (0:ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn.1)
  rw [moment,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (h hz D A hs ht m hm hd ξ b).trans_eq ?_
  rw [width,← phi_mul (m:=N) hn.1]
  ring

end
end OrbitUniform
