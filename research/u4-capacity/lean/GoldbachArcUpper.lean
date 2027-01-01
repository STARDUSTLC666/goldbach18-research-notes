import GoldbachArcLength

/-!
# A sharp dependence on arc width with a uniform remainder
-/

namespace ArcUpper
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcGram ArcBudget ArcDisk ArcLength OrbitSieve OrbitSquare MaskCapacity

def price (C : ℝ) := 4*(factor C + 176*kappa C)

theorem pos {C : ℝ} (hc : 0 ≤ C) : 0 < price C := by
  have := ArcBudget.pos hc
  have := positive hc
  unfold price
  positivity

theorem all {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q),
      unweighted q D A ≤ 2*(q:ℝ)*D.card + 144*kappa C*N*base N := by
  filter_upwards [OrbitEnergy.all_moduli hc] with N h
  intro D A hs ht q hz
  have hv := (abs_le.mp (h D A hs ht q hz (fun _ => 1) (fun _ => norm_one))).2
  rw [standard] at hv
  have hd : ((OrbitPhase.eligible D q).card:ℝ) ≤ D.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  have ha : ((OrbitPhase.eligible A q).card:ℝ) ≤ D.card := by
    rw [hs.2.2.1]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hh := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le q))
    (add_le_add hd ha) (by positivity) (Nat.cast_nonneg _)
  linarith only [hv,hh]

theorem absorb {K R L G a u v n b : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ u)
    (hL : 0 < L) (hk : 0 ≤ K) (hg : 0 ≤ G)
    (hr : 0 ≤ R) (hn : 0 ≤ n) (hq : u ≤ n)
    (h₁ : L ≤ a*(16+2*v*L)) (h₂ : K ≤ R*G*L) (h₃ : b ≤ 2*u*K + 144*R*n*G) :
    b ≤ a * (176*R*n*G + 4*v*u*K) := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have he : u*K ≤ a * (16*R*n*G + 2*v*u*K) := by
    apply le_of_mul_le_mul_right _ hL
    have hi := mul_le_mul hq h₂ hk hn
    have hj := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hu hk)
    have hs := mul_le_mul_of_nonneg_left hi hp.le
    linarith only [hj,hs]
  have hx : 0 ≤ 144*R*n*G := by positivity
  linarith only [h₃,he,le_mul_of_one_le_left hx ha]

theorem disk_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ δ : ℝ, 0 ≤ δ →
      localEnergy q D A z δ ≤ price C*N*base N + 16*δ*q*D.card := by
  filter_upwards [ArcMatrix.estimate hc,all hc,cardinal hc,ProfileSquares.asymptotics]
    with N h he hk hn
  intro D A hs ht q hz hq ho z hZ δ hd
  obtain ⟨ha,hl,hp,hw⟩ := scale_choice (N:=N) hd
  have ht' := (abs_le.mp (h D A hs ht q hz hq ho _ hp z hZ)).2
  have hc' := capture ho D A hZ hw
  have ha' : (1:ℝ) ≤ depth N δ := by exact_mod_cast ha
  have hv := absorb ha' (Nat.cast_nonneg (α:=ℝ) q) (zero_lt_one.trans_le hn.2.1)
    (Nat.cast_nonneg (α:=ℝ) D.card) (base_nonneg hn.2.1) (positive hc).le
    (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_le.mpr hq) hl (hk D A hs ht) (he D A hs ht q hz)
  have h₀ := zero_lt_one.trans_le ha'
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h₀)
  unfold price
  linarith only [hc',ht',mul_le_mul_of_nonneg_left hv h₀.le]

theorem target {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), q ≤ N → Odd q →
      ∀ z : ℂ, ‖z‖ = 1 → ∀ δ M : ℝ, 0 ≤ δ → δ*q*log N ≤ M*N →
      localEnergy q D A z δ ≤ (price C + 16*M*kappa C)*N*base N := by
  filter_upwards [disk_bound hc,cardinal hc,ProfileSquares.asymptotics] with N h hk hn
  intro D A hs ht q hz hq ho z hZ δ M hd hM
  have hv := mul_le_mul_of_nonneg_left (hk D A hs ht)
    (show 0 ≤ δ*q by positivity)
  have hw := mul_le_mul_of_nonneg_right hM (mul_nonneg (positive hc).le (base_nonneg hn.2.1))
  linarith only [h D A hs ht q hz hq ho z hZ δ hd,hv,hw]

end
end ArcUpper
