import GoldbachProductEstimate

/-!
# Counting any sifted subset of a progression through a protected point
-/

namespace ProductCount
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductWeights ProductCosts ProductException ProductWindow
  ProductTransfer ProductSum DivisorMoments

theorem divide {t x e h : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) (hh : 1/2 ≤ h)
    (hu : t * h^2 ≤ x*h + e) : t ≤ 2*x + 4*e := by
  have hp : 0 < h := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hh (mul_nonneg hx hp.le)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hh 2) he
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  linarith only [h₁,h₂,hu]

theorem price_nonneg {C : ℝ} {N : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ log N) :
    0 ≤ factor C * volume N := by
  have := Real.log_nonneg hl
  have := zero_lt_one.trans_le hl
  unfold factor volume
  positivity

theorem density_nonneg {P : Finset ℕ} {R : Table} (h : valid P R) :
    0 ≤ density P R :=
  prod_nonneg fun p hp => sub_nonneg.mpr (rate (h.1 p hp).pos (h.2 p hp)).2

def row (m d : ℕ) (T : Finset ℕ) := ∀ n ∈ T, n % m = d % m

theorem through {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ T : Finset ℕ, T ⊆ D ∨ T ⊆ A → ∀ d < N, d ∉ exceptional C N A →
    ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 → tau m ≤ (log N)^22 → row m d T →
    ∀ z : ℕ, 1 < z → z^2 ≤ level N → ∀ P R, valid P R → m.Coprime (value P) →
    mass P R ≤ 5*log (log N) → 2 * load P R ≤ log z → (∀ n ∈ T, avoids P R n) →
    (T.card:ℝ) ≤ (2 * factor C * volume N * density P R + 20 * SliceTail.err N) / m := by
  filter_upwards [ProductEstimate.estimate hc,ProfileSquares.asymptotics] with N h hN
  intro D A hs ht T hT d hd hgood m hm hx hτ hr z hz hz' P R hv hcop hμ hb ha
  have h₁ := h D A hs ht T hT d hd hgood m hm hx hτ z hz hz' P R hv hcop hμ
  have ht' (n : ℕ) (hn : n ∈ T) : weight P R z m (d % m) n = (share P R z)^2 := by
    rw [weight,onRow,ite_eq_left (hr n hn)]
    exact congrArg (· ^ 2) (on_survivors (ha n hn) z)
  rw [sum_congr rfl ht',sum_const,nsmul_eq_mul] at h₁
  let x := factor C * volume N * density P R / m
  have hx' : 0 ≤ x := div_nonneg (mul_nonneg (price_nonneg hc hN.2.1)
    (density_nonneg hv)) (Nat.cast_nonneg _)
  have he : 0 ≤ 5 * SliceTail.err N / m := by
    have := zero_lt_one.trans_le hN.2.1
    unfold SliceTail.err
    positivity
  have hh := half hv hz hb
  have hu : (T.card:ℝ) * (share P R z)^2 ≤ x * share P R z + 5*SliceTail.err N/m :=
    h₁.trans_eq (by unfold x; ring)
  exact (divide hx' he hh hu).trans_eq (by unfold x; ring)

end
end ProductCount
