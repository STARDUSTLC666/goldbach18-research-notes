import GoldbachOrbitSquare
import GoldbachOrbitMultiples

/-!
# Bounds at all moduli and a two-sided diagonal estimate at prime moduli
-/

namespace OrbitEnergy
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSquare OrbitPhase OrbitCount OrbitSieve OrbitUniform MaskCapacity

theorem all_moduli {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) →
      |energy q w D A - q.totient * (((eligible D q).card:ℝ) + (eligible A q).card)| ≤
        144*kappa C * (N:ℝ) * base N := by
  filter_upwards [OrbitAverage.internal hc] with N h
  intro D A hs ht q hz w hw
  have hd : D ⊆ D ∨ D ⊆ A := Or.inl (Subset.refl _)
  have ha : A ⊆ D ∨ A ⊆ A := Or.inr (Subset.refl _)
  have hq : 1 ≤ q := NeZero.pos q
  have hh := h D A hs ht
  refine (OrbitSquare.approx q hw hs).trans ?_
  linarith only [hh D hd D hd q hq,hh A ha D hd q hq,hh D hd A ha q hq,hh A ha A ha q hq]

theorem short {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), (q.totient:ℝ) * log N ≤ N →
      ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) →
      energy q w D A ≤ 146*kappa C * (N:ℝ) * base N := by
  filter_upwards [all_moduli hc,cardinal hc,ProfileSquares.asymptotics] with N h hk hn
  intro D A hs ht q hz hu w hw
  have hv := (abs_le.mp (h D A hs ht q hz w hw)).2
  have hd : ((eligible D q).card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_filter_le _ _)
  have ha : ((eligible A q).card:ℝ) ≤ D.card := by
    rw [hs.2.2.1]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hi := hk D A hs ht
  have hg := mul_nonneg (positive hc).le (base_nonneg hn.2.1)
  have hq := Nat.cast_nonneg (α:=ℝ) q.totient
  linarith only [hv,mul_le_mul_of_nonneg_left (hd.trans hi) hq,
    mul_le_mul_of_nonneg_left (ha.trans hi) hq,mul_le_mul_of_nonneg_left hu hg]

theorem prime {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), q.Prime → ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) →
      |energy q w D A - 2 * (q.totient:ℝ) * D.card| ≤ rate C * (N:ℝ) * base N := by
  filter_upwards [all_moduli hc,ProfileSquares.asymptotics,OrbitEuler.spare,
    SignalReadout.small 4] with N h hn hh hk
  intro D A hs ht q hz hp w hw
  have hv := abs_le.mp (h D A hs ht q hz w hw)
  have hl := zero_lt_one.trans_le hn.2.1
  have hb : 1 ≤ base N :=
    le_trans (by linarith only [hn.2.1] : 1 ≤ 2*log N)
      (((le_div_iff₀ (pow_pos hl 4)).mpr hk).trans hh)
  have hN := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) hb
  have hd := OrbitMultiples.loss (U:=D) (N:=N) hp fun x hx =>
    ⟨(hs.1 x hx).1.pos,(hs.1 x hx).2⟩
  have ha := OrbitMultiples.loss (U:=A) (N:=N) hp fun x hx =>
    ⟨lt_of_lt_of_le (by decide) (hs.2.1 x hx).1,(hs.2.1 x hx).2.1⟩
  have hf (U : Finset ℕ) : (q.totient:ℝ) * (eligible U q).card ≤ q.totient * (U.card:ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)
  have hu := hf A
  rw [← hs.2.2.1] at ha hu
  rw [rate,abs_le]
  constructor <;> linarith only [hv,hd,ha,hN,hu,hf D,Nat.cast_nonneg (α:=ℝ) N]

end
end OrbitEnergy
