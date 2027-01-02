import GoldbachQuotaPrice

/-!
# Estimate the charge to the actual deleted primes by summing once per fibre
-/

namespace QuotaFlow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftAnchor ShiftPeel ShiftCohort ShiftCore ShiftAxis ShiftDecay ShiftGeometry ShiftLocal MaskCapacity FanBudget FanScreen RootLengths TileBlock TilePartition TileSupply TileSize TilePrimes QuotaPrice

def sizeAt (q : ℕ) (D : Finset ℕ) (x : ℕ) : ℝ :=
  ((ShiftCode.fiber q D (x % q)).card:ℝ) * q

def fee (N q : ℕ) (D : Finset ℕ) (x : ℕ) :=
  price (base N) (sizeAt q D x)

def pair (N : ℕ) (D : Finset ℕ) (i : Move) (x : ℕ) :=
  fee N i.1 D x + fee N i.2 D x

def total (N : ℕ) (D : Finset ℕ) (I : Finset Move) (μ : Move → ℝ) (x : ℕ) :=
  ∑ i ∈ I, μ i * pair N D i x

def amount (I : Finset Move) (μ : Move → ℝ) := ∑ i ∈ I, μ i

def drift (C : ℝ) (N : ℕ) := 4 * sqrt (sqrt N) * tolerance C N

variable {N q : ℕ} {D A : Finset ℕ} {C : ℝ} {I : Finset Move} {μ : Move → ℝ}

theorem periodic (N q : ℕ) (D : Finset ℕ) : PeriodicSieve.PeriodicAt q (fee N q D) := by
  intro n m h
  unfold fee sizeAt
  rw [show n % q = m % q from h]

theorem sum_fee (hb : 0 ≤ base N) (hq : 0 < q) (D : Finset ℕ) :
    ∑ d ∈ D, fee N q D d ≤ base N / 2 := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hq : (0:ℝ)<q)
  rw [PeriodicSieve.by_class hq (periodic N q D),sum_mul]
  have hh : ∑ _r ∈ range q, base N / 2 = base N / 2 * q := by
    rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
  refine (sum_le_sum ?_).trans_eq hh
  intro r hr
  rw [mul_right_comm]
  unfold fee sizeAt
  rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
  exact QuotaPrice.cap hb (by positivity)

theorem nn (hb : 0 ≤ base N) (hw : ∀ i ∈ I, 0 ≤ μ i) (D : Finset ℕ) (x : ℕ) :
    0 ≤ total N D I μ x := by
  apply sum_nonneg
  intro i hi
  exact mul_nonneg (hw i hi) (add_nonneg (range_price hb _).1 (range_price hb _).1)

theorem deleted (hb : 0 ≤ base N) (hi : I ⊆ moduli N ×ˢ moduli N)
    (hw : ∀ i ∈ I, 0 ≤ μ i) (D : Finset ℕ) :
    ∑ d ∈ D, total N D I μ d ≤ amount I μ * base N := by
  unfold total amount
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i h
  obtain ⟨hp,hq⟩ := mem_product.mp (hi h)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw i h)
  unfold pair
  rw [sum_add_distrib]
  exact (add_le_add (sum_fee hb (RootLengths.valid hp).1 D)
    (sum_fee hb (RootLengths.valid hq).1 D)).trans_eq (add_halves _)

theorem from_one (hc : 0 ≤ C) (hl : 1 ≤ log N) (hb : 0 ≤ base N)
    (hs : Shape N D A) (ht : Tests C N D A) (hq : q ∈ moduli N) :
    ∑ a ∈ A, fee N q D a ≤ (∑ d ∈ D, fee N q D d) + drift C N := by
  obtain ⟨h₁,h₂⟩ := RootLengths.valid hq
  have h := (abs_le.mp (RootTransfer.periodic hc hl hs ht h₁ h₂
    (periodic N q D) (M:=1) (fun x => by
      unfold fee
      rw [abs_of_nonneg (range_price hb _).1]
      exact (range_price hb _).2))).1
  have hn : 0 ≤ tolerance C N := by unfold tolerance; positivity
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₂) (by norm_num : (0:ℝ)≤4)) hn
  unfold drift
  linarith only [h,he]

theorem transfer (hc : 0 ≤ C) (hl : 1 ≤ log N) (hb : 0 ≤ base N)
    (hs : Shape N D A) (ht : Tests C N D A) (hi : I ⊆ moduli N ×ˢ moduli N)
    (hw : ∀ i ∈ I, 0 ≤ μ i) :
    ∑ a ∈ A, total N D I μ a ≤ (∑ d ∈ D, total N D I μ d) + amount I μ * (2*drift C N) := by
  unfold total amount
  rw [sum_comm,sum_comm (s:=D),sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i h
  obtain ⟨hp,hq⟩ := mem_product.mp (hi h)
  rw [← mul_sum,← mul_sum,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw i h)
  unfold pair
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [from_one hc hl hb hs ht hp,from_one hc hl hb hs ht hq]

end
end QuotaFlow
