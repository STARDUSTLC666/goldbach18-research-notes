import GoldbachDeficitRow
import GoldbachDeficitAverage

/-!
# A weighted inequality with arbitrary nonnegative penalties in any admissible row
-/

namespace DeficitDual
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows DeficitMass DeficitDensity DeficitAverage DeficitRow PrimeFamilies
  ProductException ExplicitCertificates
open MarkedUniform (levelZ)

def survivors (U B : Finset ℕ) (R : Table) := U.filter (avoids B R)

theorem average (U B : Finset ℕ) (R : Table) (a : ℕ → ℝ) :
    ∑ n ∈ U, exp (-penalty B R a n) =
      ∑ J ∈ B.powerset, prob B a J * ((survivors U J R).card:ℝ) := by
  simp_rw [← point]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem weighted {U B : Finset ℕ} {R : Table} {a : ℕ → ℝ} {X Z : ℝ}
    (hg : good B) (hr : valid B R) (ha : ∀ p ∈ B, 0 ≤ a p) (hx : 0 ≤ X)
    (hc : ∀ J ⊆ B, ((survivors U J R).card:ℝ) ≤ X * remaining J R + Z) :
    ∑ n ∈ U, exp (-penalty B R a n) ≤ X * exp (-gain B R a) + Z := by
  have h₁ (J : Finset ℕ) (hj : J ∈ B.powerset) :
      prob B a J * ((survivors U J R).card:ℝ) ≤
      X * (prob B a J * remaining J R) + prob B a J * Z :=
    (mul_le_mul_of_nonneg_left (hc J (mem_powerset.mp hj)) (pos ha J)).trans_eq (by ring)
  rw [average]
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,one,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (moment hg hr a) hx) le_rfl

theorem price_nn {C : ℝ} {N : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ log N) (m : ℕ) :
    0 ≤ price C N m := by
  have := Real.log_nonneg hl
  have := zero_lt_one.trans_le hl
  unfold DeficitRow.price ProductJoint.coeff ProductCosts.factor CapacityUpper.sizeScale
  positivity

theorem main {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → FreeCoverage.rough (levelZ N) U →
    ∀ d < N, d ∉ exceptional C N A → ∀ m, permitted N m → ProductCount.row m d U →
    ∀ B ⊆ usable N m, ∀ R : Table, valid B R → charge B R ≤ 5 * log (cutoff N) →
    ∀ a : ℕ → ℝ, (∀ p ∈ B, 0 ≤ a p) →
      ∑ n ∈ U, exp (-penalty B R a n) ≤ price C N m * exp (-gain B R a) + loss C N m := by
  filter_upwards [row_bound hc,ProfileSquares.asymptotics] with N hh h
  intro D A hs ht U hU hu d hd hgood m hm hr B hi R hR hw a ha
  have hg := (ClassLift.good_others _ _).sub hi
  refine weighted hg hR ha (price_nn hc h.2.1 m) fun J hj => ?_
  have hf : survivors U J R ⊆ U := filter_subset _ _
  exact hh D A hs ht _ (hU.imp (hf.trans ·) (hf.trans ·))
    (fun n hn => hu n (hf hn)) d hd hgood m hm (fun n hn => hr n (hf hn)) J (hj.trans hi)
    R (fun p hp => hR p (hj hp)) ((monotone hg hR hj).trans hw) (fun _ hn => (mem_filter.mp hn).2)

end
end DeficitDual
