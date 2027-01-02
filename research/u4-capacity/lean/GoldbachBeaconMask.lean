import GoldbachBeaconWeights

/-!
# Separating the large prime factors of a one-residue sieve
-/

namespace BeaconMask
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconWeights SieveDiagonal ProductMean EulerBounds

def small (z : ℕ) := value z.primesLE
def beyond (z Z : ℕ) := value (Z.primesLE \ z.primesLE)
def part (z : ℕ) {Z : ℕ} (hZ : 1 ≤ Z) := trim (beyond z Z) 0 (coeffs (Even.zero (α:=ℕ)) hZ)
def mask (P n : ℕ) : ℝ := if P.Coprime n then 1 else 0

variable {z Z n P : ℕ}

theorem good_diff (z Z : ℕ) : good (Z.primesLE \ z.primesLE) :=
  (good_primes Z).sub sdiff_subset

theorem cop (z Z : ℕ) : (small z).Coprime (beyond z Z) := by
  unfold small beyond value
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  have hq' := mem_sdiff.mp hq
  exact (Nat.coprime_primes (good_primes _ p hp) (good_primes _ q hq'.1)).mpr
    (fun h => hq'.2 (h ▸ hp))

theorem join (hz : z ≤ Z) : small z * beyond z Z = small Z := by
  unfold small beyond value
  rw [mul_comm,prod_sdiff (PrimeWindow.nested hz)]

theorem agree (hZ : 1 ≤ Z) (hn : (small z).Coprime n) :
    part z hZ n = ((coeffs Even.zero hZ).kernel 0).weight n := by
  rw [part,trim,SquareSieve.Coeff.value]
  refine congrArg (fun x : ℝ => x^2) (sum_congr rfl fun d hd => ?_)
  by_cases h : Squarefree d
  · by_cases he : n*n ≡ n*0 [MOD d]
    · have hn' : d ∣ n*n := Nat.modEq_zero_iff_dvd.mp (by simpa using he)
      have hi : d ∣ beyond z Z := by
        have hs := Nat.primeFactors_mono (BeaconTransfer.divides h (mem_Icc.mp hd).2)
          (good_primes Z).pos.ne'
        rw [(good_primes Z).pf] at hs
        rw [← value_pf h]
        refine value_dvd fun p hp => mem_sdiff.mpr ⟨hs hp,fun hx => ?_⟩
        have hb : p ∣ small z := dvd_prod_of_mem (fun i => i) hx
        have hw := (Nat.dvd_of_mem_primeFactors hp).trans hn'
        have hp' := Nat.prime_of_mem_primeFactors hp
        have hh := hp'.dvd_mul.mp hw
        exact hp'.coprime_iff_not_dvd.mp (hn.of_dvd_left hb) (hh.elim id id)
      exact ite_eq_left hi
    simp only [SquareSieve.Coeff.atom,ite_eq_right he,ite_self]
  simp [SquareSieve.Coeff.atom,coeffs,coef,h]

theorem unit_period (P : ℕ) : PeriodicAt P (mask P) := by
  intro x y h
  have he : P.Coprime x ↔ P.Coprime y := ⟨fun hx => (BeaconCells.units h hx.symm).symm,
    fun hy => (BeaconCells.units h.symm hy.symm).symm⟩
  simp only [mask,he]

theorem density (z : ℕ) : mean (small z) (mask (small z)) * E z.primesLE = 1 := by
  have hs := good_primes z
  have hp : (0:ℝ) < small z := Nat.cast_pos.mpr hs.pos
  have ht := PrismMass.density _ hs.sq
  rw [hs.pf] at ht
  unfold mean mask
  rw [sum_boole,← Nat.totient_eq_card_coprime,div_mul_eq_mul_div]
  exact (div_eq_iff hp.ne').mpr (by rw [one_mul];exact ht)

theorem upper (hz : z ≤ Z) (hZ : 1 ≤ Z) :
    mean (beyond z Z) (part z hZ) ≤ 1 / SieveFamily.total 0 Z * E z.primesLE := by
  have h₁ : 0 < small z := (good_primes z).pos
  have h₂ : 0 < beyond z Z := (good_diff z Z).pos
  have he := separate h₁ h₂ (cop z Z) (unit_period (small z)) (periodic (short _ 0 (coeffs Even.zero hZ)))
  change mean (small z * beyond z Z) (fun n => mask (small z) n * part z hZ n) =
    mean (small z) (mask (small z)) * mean (beyond z Z) (part z hZ) at he
  rw [join hz] at he
  have hu : mean (small z) (mask (small z)) * mean (beyond z Z) (part z hZ) ≤
      1 / SieveFamily.total 0 Z := by
    rw [← he]
    refine (monotone _ (g:=((coeffs Even.zero hZ).kernel 0).weight) ?_).trans
      (computed Even.zero hZ)
    intro n
    by_cases hn : (small z).Coprime n
    · simp only [mask,ite_eq_left hn,one_mul,agree hZ hn,le_refl]
    rw [mask,ite_eq_right hn,zero_mul]
    exact ((coeffs Even.zero hZ).kernel 0).positive _
  have hv := mul_le_mul_of_nonneg_right hu (show 0 ≤ E z.primesLE from
    prod_nonneg (fun p hp => zero_le_one.trans (factor_ge (good_primes _ p hp))))
  rwa [mul_right_comm,density,one_mul] at hv

end
end BeaconMask
