import GoldbachOffsetEnergy

/-!
# Avoiding the reflected residue at many primes inside one arbitrary class

The modulus m and its representative U determine the progression. The
complement is always N-a. At primes dividing m the shifts supply φ(m)
admissible endpoints, regardless of U.
-/

namespace OffsetSieve
open Filter Finset Real ClassLift ClassParameters ClassCapacity PeriodicSieve
  SieveDiagonal PrimeFamilies MarkedUniform ProfileTransfer MaskedTarget
  ProfileDivisors SemiprimeReduction SquareSieve SliceKernel MaskCapacity
  AveragedRow EulerBounds
open scoped Classical
noncomputable section

def allowed (N : ℕ) (J : Finset ℕ) := N.primesLE \ J

theorem passes {N U z m M a x : ℕ} {J : Finset ℕ} (hz : 1 ≤ z) (hzN : z ≤ N)
    (hM : Auxiliary N z (allowed N J) M)
    (hj : ∀ p ∈ J, ¬p ∣ m) (haj : ∀ p ∈ J, ¬p ∣ N-a) (haN : a < N)
    (ha : ∀ l ∈ z.primesLE, ¬l ∣ a)
    (hx : m.Coprime (x+(U-a)/m)) (l : ℕ) (hl : l ∈ z.primesLE) :
    ¬ l ∣ SliceKernel.lift U (z^2) m a + T (z^2) m * x ∧
    ¬ SliceKernel.lift U (z^2) m a + T (z^2) m * x ≡ M [MOD l] := by
  have hpr := (Nat.mem_primesLE.mp hl).2
  have hh : SliceKernel.lift U (z^2) m a + T (z^2) m * x =
      w (z^2) m * a + T (z^2) m * ((x+(U-a)/m) + m*(a/m)) := by
    unfold SliceKernel.lift
    ring
  rw [hh]
  have hlN := PrimeWindow.nested hzN hl
  have hl' := PrimeWindow.nested (le_self_pow₀ hz (by decide : 2 ≠ 0)) hl
  by_cases hd : l ∣ m
  · have hn := at_masked (Q:=z^2) (a:=a) (x:=a/m) (u:=x+(U-a)/m) hpr hd
      (fun h => Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hpr,hd,h⟩ hx)
    have hzero := hM.vanish l (Finset.mem_sdiff.mpr ⟨hlN,fun h => hj l h hd⟩)
    exact ⟨hn,fun he => hn ((he.dvd_iff (dvd_refl _)).mpr hzero)⟩
  have he := at_unmasked (u:=x+(U-a)/m) (x:=a/m) (a:=a) hl' hd
  refine ⟨fun h => ha l hl ((he.dvd_iff (dvd_refl _)).mp h),fun h => ?_⟩
  have hv := he.symm.trans h
  by_cases hm : l ∈ allowed N J
  · exact ha l hl ((hv.dvd_iff (dvd_refl _)).mpr (hM.vanish l hm))
  have hlJ : l ∈ J := Classical.byContradiction fun hn => hm (Finset.mem_sdiff.mpr ⟨hlN,hn⟩)
  exact haj l hlJ ((Nat.modEq_iff_dvd' haN.le).mp (hv.trans (hM.same l hl hm)))

theorem progression {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ U : ℕ, N ≤ U → ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 →
      ∀ J : Finset ℕ, (∀ p ∈ J, ¬p ∣ N) → (∀ p ∈ J, ¬p ∣ m) →
      ∀ A : Finset ℕ, (∀ a ∈ A, a < N) → ∀ V ⊆ balanced C N A,
      (∀ a ∈ V, m ∣ U-a ∧ ∀ p ∈ J, ¬p ∣ N-a) →
      (m.totient:ℝ)*(V.card:ℝ) ≤ coeff C * base N * E (allowed N J) := by
  filter_upwards [OffsetEnergy.weighted_all hc,ClassParameters.levels,
    ClassParameters.range_bound hc,eventually_ge_atTop 1] with N hw hv hr hn
  intro he U hU m hm hle J hj hJ A ha V hs hV
  have hz := hv.1
  let z := levelZ N
  have hz' : z ≤ level N := (le_self_pow₀ hz (by decide : 2 ≠ 0)).trans hv.2.1
  have hzN : z ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact ((Nat.cast_le.mpr hz').trans hr.2.1).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast hn) (by decide)⟩)
  have hg : good (allowed N J) := fun _ hp =>
    (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  obtain ⟨M,hM⟩ := build hn he z hg
  have hf : N.primeFactors ⊆ allowed N J := fun p hp => Finset.mem_sdiff.mpr
    ⟨Nat.mem_primesLE.mpr ⟨Nat.le_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hp⟩,
      fun h => hj p h (Nat.mem_primeFactors.mp hp).2.1⟩
  have hP : P M = E (allowed N J) := by rw [P,hM.factors,union_eq_right.mpr hf]
  let c := coeffs hM.even hz
  let k := c.kernel M
  let F := fun x a => weighted U m (shift k (T (z^2) m * x)) a
  have low (a : ℕ) (h : a ∈ V) : (m.totient:ℝ) ≤ ∑ x ∈ range m, F x a := by
    have hb := hs h
    have hlt := ha _ (mem_core.mp hb).1
    have hav (l : ℕ) (hl : l ∈ z.primesLE) : ¬l ∣ a :=
      ClassProfile.avoids hr.1 hb (Nat.mem_primesLE.mp hl).2 ((Nat.mem_primesLE.mp hl).1.trans hz')
    rw [← units hm ((U-a)/m)]
    refine sum_le_sum fun x _ => ?_
    split
    next hx =>
      unfold F
      rw [weighted,ite_eq_left (hV a h).1]
      exact (ClassProgression.survives c (passes hz hzN hM hJ (hV a h).2 hlt hav hx)).symm.le
    exact SliceKernel.nonneg _ _ _ _
  have hi (x : ℕ) (_ : x ∈ range m) :
      ∑ a ∈ V, F x a ≤ coeff C * base N * E (allowed N J) / m := by
    rw [← hP]
    exact (sum_le_sum_of_subset_of_nonneg (f:=F x) hs
      (fun _ _ _ => SliceKernel.nonneg _ _ _ _)).trans
      (hw hz U hU m hm hle _ M hM _ (invariant k (T (z^2) m*x)) A ha)
  have h := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  have hu := h.trans (sum_le_sum hi)
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _
    (by exact_mod_cast (show m ≠ 0 by omega) : (m:ℝ) ≠ 0)] at hu
  rw [mul_comm]
  exact hu

end
end OffsetSieve
