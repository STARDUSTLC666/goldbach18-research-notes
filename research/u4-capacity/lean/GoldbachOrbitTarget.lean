import GoldbachOrbitUniform

/-!
# Target-scale upper bounds on thin families, and cancellation between arbitrary translates
-/

namespace OrbitTarget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSieve OrbitGroup OrbitHigh OrbitUniform OrbitEuler MaskCapacity ClassParameters

theorem rate_pos {C : ℝ} (hc : 0 ≤ C) : 0 < rate C := by
  have := positive hc
  unfold rate
  positivity

theorem centered {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ m : ℕ, ∀ (_ : NeZero m), ∀ (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (b : Bool),
      |moment b (family hd ξ) D A - (m.totient:ℝ)*D.card / N.totient| ≤
        36 * rate C * scale N := by
  filter_upwards [estimate hc,width_bounds] with N h hn
  intro hz D A hs ht m hm hd ξ b
  refine (h hz D A hs ht m hm hd ξ b).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hn.2 (rate_pos hc).le]

theorem oscillation {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ m : ℕ, ∀ (_ : NeZero m), ∀ (hd : m ∣ N) (ξ η : DirichletCharacter ℂ N) (b d : Bool),
      |moment b (family hd ξ) D A - moment d (family hd η) D A| ≤
        2 * rate C * width N := by
  filter_upwards [estimate hc] with N h
  intro hz D A hs ht m hm hd ξ η b d
  have hh := h hz D A hs ht m hm hd
  have he := hh η d
  rw [abs_sub_comm] at he
  exact (abs_sub_le _ _ _).trans ((add_le_add (hh ξ b) he).trans_eq (by ring))

theorem thin {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ m : ℕ, ∀ (_ : NeZero m), ∀ (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (b : Bool),
      (m.totient:ℝ) * log N ≤ N →
      |moment b (family hd ξ) D A| ≤ (rate C+kappa C) * width N := by
  filter_upwards [estimate hc,cardinal hc,ProfileSquares.asymptotics] with N h hk hn
  intro hz D A hs ht m hm hd ξ b hu
  have hh := h hz D A hs ht m hm hd ξ b
  have hp : (0:ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn.1)
  have hg := mul_nonneg (positive hc).le (base_nonneg hn.2.1)
  have hx : (m.totient:ℝ)*D.card / N.totient ≤ kappa C * width N := by
    rw [div_le_iff₀ hp,width]
    have hi := mul_le_mul_of_nonneg_left (hk D A hs ht) (Nat.cast_nonneg (α:=ℝ) m.totient)
    have hj := mul_le_mul_of_nonneg_left hu hg
    conv_rhs => rw [show kappa C * (P N * base N) * N.totient =
      kappa C * base N * ((N.totient:ℝ) * P N) by ring,phi_mul hn.1]
    linarith only [hi,hj]
  rw [add_mul,abs_le]
  constructor <;> linarith only [hx,abs_le.mp hh,
    show 0 ≤ (m.totient:ℝ)*D.card / N.totient by positivity]

theorem target {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ m : ℕ, ∀ (_ : NeZero m), ∀ (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (b : Bool),
      (m.totient:ℝ) * log N ≤ N.totient * log (log N) →
      |moment b (family hd ξ) D A| ≤ (36 * rate C+kappa C) * scale N := by
  filter_upwards [centered hc,cardinal hc,ProfileSquares.asymptotics] with N h hk hn
  intro hz D A hs ht m hm hd ξ b hu
  have hh := h hz D A hs ht m hm hd ξ b
  have hp : (0:ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn.1)
  have hg := mul_nonneg (positive hc).le (base_nonneg hn.2.1)
  have hx : (m.totient:ℝ)*D.card / N.totient ≤ kappa C * scale N := by
    rw [div_le_iff₀ hp,← base_scale]
    have hi := mul_le_mul_of_nonneg_left (hk D A hs ht) (Nat.cast_nonneg (α:=ℝ) m.totient)
    linarith only [hi,mul_le_mul_of_nonneg_left hu hg]
  rw [add_mul,abs_le]
  constructor <;> linarith only [hx,abs_le.mp hh,
    show 0 ≤ (m.totient:ℝ)*D.card / N.totient by positivity]

end
end OrbitTarget
