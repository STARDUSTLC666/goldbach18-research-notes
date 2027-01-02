import GoldbachBeaconMask
import GoldbachBeaconMass

/-!
# A two-level upper bound on the core with a short expansion
-/

namespace BeaconBand
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconWeights BeaconMask SieveDiagonal EulerBounds

variable {N z Z : ℕ} {A : Finset ℕ} {U : ℝ}

theorem rough (a : ℕ) (ha : a ∈ core U N A) (hl : (Z:ℝ) ≤ lower U N) :
    (small Z).Coprime a := by
  obtain ⟨_,p,r,hp,hr,hpr,he,hy,_⟩ := mem_core.mp ha
  rw [← he]
  unfold small value
  refine Nat.Coprime.prod_left fun i hi => ?_
  obtain ⟨hi,hq⟩ := Nat.mem_primesLE.mp hi
  have h : i < p := hi.trans_lt (Nat.cast_lt (α:=ℝ) |>.mp (hl.trans_lt hy))
  exact Nat.Coprime.mul_right ((Nat.coprime_primes hq hp).mpr h.ne)
    ((Nat.coprime_primes hq hr).mpr (h.trans_le hpr).ne)

theorem untouched (hZ : 1 ≤ Z) (hz : z ≤ Z) (a : ℕ) (ha : a ∈ core U N A)
    (hl : (Z:ℝ) ≤ lower U N) : part z hZ a = 1 := by
  have hw := rough a ha hl
  have hx := hw.of_dvd_left (show small z ∣ small Z from value_dvd (PrimeWindow.nested hz))
  rw [agree hZ hx]
  apply ClassProgression.survives
  intro p hp
  have hh := (good_primes Z p hp).coprime_iff_not_dvd.mp
    (hw.of_dvd_left (show p ∣ small Z from dvd_prod_of_mem (fun x => x) hp))
  exact ⟨hh,fun h => hh (Nat.modEq_zero_iff_dvd.mp h)⟩

theorem main {x : ℕ} (he : Even N) (hx : BeaconMass.ready x) (ht : 1 ≤ Z)
    (hz : x^16 ≤ Z) (hm : log N ≤ 2048 * SieveFamily.total 0 Z)
    (hN : (1:ℝ) < N) (hy : ((Z^2:ℕ):ℝ)^2 ≤ lower U N)
    (hy' : 0 < lower U N) (hl : log N/3 ≤ log (lower U N))
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a < N ∧ ¬a.Prime) :
    let w := coeffs he (one_le_pow₀ hx.1.le (n:=16))
    ∑ a ∈ core U N A, (w.kernel N).weight a ≤
      (6*(N:ℝ)/log N)*(2097152 * E N.primeFactors / (log N * log x)) *
        PrimeBand.weight (lower U N) (sqrt N) + sqrt N*((Z^2:ℕ):ℝ)^4 := by
  let z := x^16
  let w := coeffs he (one_le_pow₀ hx.1.le (n:=16))
  let f := (w.kernel N).weight
  let g := part z ht
  have hz₁ : 1 ≤ z := w.pos
  have hb : z^2 * Z^2 ≤ (Z^2)^2 := by
    rw [sq (Z^2)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hz 2)
  have hZ := Nat.cast_le (α:=ℝ) |>.mpr hb
  rw [Nat.cast_pow (Z^2)] at hZ
  have hv : (Z:ℝ) ≤ lower U N := (Nat.cast_le (α:=ℝ) |>.mpr
    ((le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0)).trans
      (le_self_pow₀ (one_le_pow₀ ht) (by decide : (2:ℕ) ≠ 0)))).trans
        (by rw [Nat.cast_pow (Z^2)]; exact hy)
  have h₁ : 0 < small z := (good_primes z).pos
  have h₂ : 0 < beyond z Z := (good_diff z Z).pos
  have hf : ProductSeries.series (small z) (z^2) (z^2) f := full he hz₁
  have hg : ProductSeries.series (beyond z Z) (Z^2) (Z^2) g := short _ 0 (coeffs Even.zero ht)
  have hp (n : ℕ) : 0 ≤ g n := by unfold g part trim;exact sq_nonneg _
  have hE := zero_le_one.trans (UniformPairs.factor_one N)
  have hpos : 0 ≤ mean (beyond z Z) g := by unfold mean; exact div_nonneg (sum_nonneg fun n _ => hp n) (by positivity)
  have hu : mean (small z * beyond z Z) (fun n => f n * g n) ≤
      2097152 * E N.primeFactors / (log N * log x) := by
    rw [ProductMean.separate h₁ h₂ (cop z Z) (periodic hf) (periodic hg)]
    exact (mul_le_mul (computed he hz₁) (BeaconMask.upper hz ht) hpos
      (one_div_nonneg.mpr (SieveFamily.total_pos he hz₁).le)).trans
      (BeaconMass.combined (by exact_mod_cast hN.le) he (log_pos hN) hx ht hm)
  have h := ProductBand.core_bound (A:=A) (product hf hg) (Nat.mul_pos h₁ h₂)
    (fun n => mul_nonneg ((w.kernel N).positive n) (hp n)) hN (hZ.trans hy) hy' hl ha
    (by have := Real.log_natCast_nonneg x;have := log_pos hN;positivity) hu
  have hEq : (∑ a ∈ core U N A, f a) = ∑ a ∈ core U N A, f a * g a :=
    sum_congr rfl fun n hn => by rw [show g n = 1 from untouched ht hz n hn hv,mul_one]
  refine hEq.trans_le (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))))
  exact (mul_self_le_mul_self (by positivity) hZ).trans_eq (by ring)

end
end BeaconBand
