import GoldbachBeaconMotion

/-!
# The same obstruction persists after changes and on every allowed multiple
-/

namespace BeaconSpread
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconMotion BeaconLevels BeaconWitness BeaconNormal FanFactor SignalLift

variable {q m a N : ℕ} {C B : ℝ} {D A D' A' : Finset ℕ}

theorem lift_cost (hd : q ∣ m) (χ : DirichletCharacter ℂ q) (S : Finset ℕ) :
    ‖test (DirichletCharacter.changeLevel hd χ) S - test χ S‖ ≤ ((losses m S).card:ℝ) := by
  unfold test losses
  rw [← sum_sub_distrib,card_filter,Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  by_cases h : i.Coprime m
  · have he : DirichletCharacter.changeLevel hd χ (i:ZMod m) = χ (i:ZMod q) := by
      simpa using χ.changeLevel_eq_cast_of_dvd' hd (a:=(i:ℤ)) (Nat.isCoprime_iff_coprime.mpr h)
    simp [h,he]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime i m).mp h),
    ite_eq_left h,Nat.cast_one,zero_sub,norm_neg]
  exact χ.norm_le_one _

theorem multiples (hs : Shape N D A) (hp : Principal C N D A)
    (hd : q ∣ m) (hm : 0 < m) (hb : (m:ℝ) ≤ sqrt N) (χ : DirichletCharacter ℂ q) :
    let ψ := DirichletCharacter.changeLevel hd χ
    ‖test χ A - test χ D‖ ≤ ‖test ψ A - test ψ D‖ + tolerance C N + 2*sqrt N := by
  let ψ := DirichletCharacter.changeLevel hd χ
  have hu := hp m hm hb
  rw [gap_formula m hs.2.2.1] at hu
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (losses_prime hm (D:=D) (fun n hn => (hs.1 n hn).1))
  have h₁ := lift_cost hd χ A
  rw [norm_sub_rev] at h₁
  have h₂ := lift_cost hd χ D
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (test χ A) (test ψ A) (test χ D)
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (test ψ A) (test ψ D) (test χ D)
  dsimp only [ψ] at *
  linarith only [h₁,h₂,h₃,h₄,hh,hb,(abs_le.mp hu).1]

theorem movement (he : D.card = A.card) (he' : D'.card = A'.card)
    (χ : DirichletCharacter ℂ q) :
    ‖test χ A' - test χ D'‖ ≤ ‖test χ A - test χ D‖ + 2 * distance D A D' A' := by
  let r := distance D A D' A'
  refine edit he he' (le_refl r) χ (le_add_of_nonneg_right (by positivity)) ?_
  intro i j
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul,Complex.norm_natCast,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
    linarith only [χ.norm_le_one (i:ZMod q),χ.norm_le_one (j:ZMod q)])) (Nat.cast_nonneg _)

theorem margin (C : ℝ) (a : ℕ) : ∀ᶠ N : ℕ in atTop, 8*tolerance C N < threshold a N := by
  filter_upwards [BeaconLevels.high (C+1) a,TwistLevels.grow.eventually
    (eventually_ge_atTop 8)] with N ht hl
  change 8 ≤ log N at hl
  have h : 0 < log N := by linarith only [hl]
  rw [tolerance,Real.rpow_add_one h.ne',← mul_assoc] at ht
  rw [tolerance,mul_comm (8:ℝ)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (by positivity)) ht

theorem robust (hc : 0 ≤ C) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, clear C a N → ∀ D A, Shape N D A → Principal C N D A →
      ∃ q : ℕ, 0 < q ∧ Squarefree q ∧ N.Coprime q ∧ (q:ℝ) ≤ log N ^ (a*32) ∧
        (q:ℝ) ≤ sqrt N ∧ ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧
          ∀ m : ℕ, 0 < m → (m:ℝ) ≤ sqrt N → ∀ h : q ∣ m,
            let ψ := DirichletCharacter.changeLevel h χ
            ψ ≠ 1 ∧ ∀ D' A' : Finset ℕ, D'.card = A'.card →
              4*(distance D' A' D A:ℝ) ≤ threshold a N →
              tolerance C N < ‖test ψ A' - test ψ D'‖ := by
  filter_upwards [margin C a,ProfileSquares.asymptotics] with N h hn
  intro hv D A hs hp
  obtain ⟨q,hq,hw,hu,hl,hh,_,χ,hχ,hv'⟩ := hv.2.2 D A hs hp
  refine ⟨q,hq,hw,hu,hl,hh,χ,hχ,?_⟩
  intro m hm hb hd
  let ψ := DirichletCharacter.changeLevel hd χ
  have hT : sqrt N ≤ tolerance C N := le_mul_of_one_le_right (sqrt_nonneg _)
    (Real.one_le_rpow hn.2.1 hc)
  have ht := multiples hs hp hd hm hb χ
  change ‖test χ A - test χ D‖ ≤ ‖test ψ A - test ψ D‖ + tolerance C N + 2*sqrt N at ht
  change ψ ≠ 1 ∧ _
  constructor
  · intro h₀
    have h₁ : ‖test ψ A - test ψ D‖ ≤ tolerance C N := by rw [h₀];exact hp m hm hb
    linarith only [h₁,ht,hT,h,hv',sqrt_nonneg (N:ℝ)]
  intro D' A' he' hx
  have hm' := movement he' hs.2.2.1 ψ
  change tolerance C N < ‖test ψ A' - test ψ D'‖
  linarith only [hx,hm',ht,hT,h,hv']

end
end BeaconSpread
