import GoldbachDivisor

/-!
# Translate the divided congruence through every residue modulo m

After summation each rough input in the chosen progression is counted
at least φ(m) times, including when the complementary quotient shares
prime factors with m.
-/

namespace AveragedRow
open Filter Finset Real ClassLift ClassParameters SingleDivisor ClassCapacity
  PeriodicSieve SieveDiagonal PrimeFamilies MarkedUniform ProfileTransfer
  MaskedTarget ProfileDivisors SwapAveraging SemiprimeReduction SquareSieve
  SliceKernel ReflectedCounts MaskCapacity
open scoped Classical
noncomputable section

def shift {Q : ℕ} (k : Kernel Q) (b : ℕ) : Kernel Q where
  term q n := k.term q (n+b)
  periodic q hq _ _ h := k.periodic q hq _ _ (h.add_right b)
  bound q hq n := k.bound q hq (n+b)
  positive n := k.positive (n+b)

theorem invariant {Q : ℕ} (k : Kernel Q) (b : ℕ) : (shift k b).energy = k.energy :=
  sum_congr rfl fun q hq => ClassProgression.shifted_mean (mem_Icc.mp hq).1 (k.periodic q hq)

theorem units {m : ℕ} (hm : 1 ≤ m) (u : ℕ) :
    (∑ x ∈ range m, if m.Coprime (x+u) then (1:ℝ) else 0) = m.totient := by
  let f (r : ℕ) : ℝ := if m.Coprime r then 1 else 0
  have hp : PeriodicAt m f := by
    intro n r h
    have he : m.Coprime n ↔ m.Coprime r := by
      change m.gcd n = 1 ↔ m.gcd r = 1
      rw [Nat.gcd_rec m n,Nat.gcd_rec m r,show n % m = r % m from h]
    simp only [f,he]
  have he := ClassProgression.shifted_mean (b:=u) hm hp
  unfold mean at he
  have he' := (div_left_inj₀ (by exact_mod_cast (show m ≠ 0 by omega) : (m:ℝ) ≠ 0)).mp he
  refine he'.trans ?_
  unfold f
  rw [sum_boole,Nat.totient_eq_card_coprime]

theorem passes {N z m M a x : ℕ} (hz : 1 ≤ z) (hzN : z ≤ N)
    (hM : Auxiliary N z (m.primeFactors ∪ N.primesLE) M)
    (ha : ∀ l ∈ z.primesLE, ¬l ∣ a)
    (hx : m.Coprime (x+(N-a)/m)) (l : ℕ) (hl : l ∈ z.primesLE) :
    ¬ l ∣ SliceKernel.lift N (z^2) m a + T (z^2) m * x ∧
    ¬ SliceKernel.lift N (z^2) m a + T (z^2) m * x ≡ M [MOD l] := by
  have hpr := (Nat.mem_primesLE.mp hl).2
  have hh : SliceKernel.lift N (z^2) m a + T (z^2) m * x =
      w (z^2) m * a + T (z^2) m * ((x+(N-a)/m) + m*(a/m)) := by
    unfold SliceKernel.lift
    ring
  rw [hh]
  have hzero := hM.vanish l (mem_union_right _ (PrimeWindow.nested hzN hl))
  suffices hk : ¬l ∣ w (z^2) m * a + T (z^2) m * ((x+(N-a)/m) + m*(a/m)) from
    ⟨hk,fun he => hk ((he.dvd_iff (dvd_refl _)).mpr hzero)⟩
  by_cases hd : l ∣ m
  · apply at_masked hpr hd
    exact fun h => Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hpr,hd,h⟩ hx
  have hl' := PrimeWindow.nested (le_self_pow₀ hz (by decide : 2 ≠ 0)) hl
  have he := at_unmasked (u:=x+(N-a)/m) (x:=a/m) (a:=a) hl' hd
  exact fun h => ha l hl ((he.dvd_iff (dvd_refl _)).mp h)

theorem majorize {N z m M a : ℕ} (hm : 1 ≤ m) (hz : 1 ≤ z) (hzN : z ≤ N)
    (hM : Auxiliary N z (m.primeFactors ∪ N.primesLE) M)
    (c : Coeff z) (hd : m ∣ N-a) (ha : ∀ l ∈ z.primesLE, ¬l ∣ a) :
    (m.totient:ℝ) ≤ ∑ x ∈ range m,
      weighted N m (shift (c.kernel M) (T (z^2) m * x)) a := by
  rw [← units hm ((N-a)/m)]
  refine sum_le_sum (fun x _ => ?_)
  split
  next hx =>
    rw [weighted,ite_eq_left hd]
    exact (ClassProgression.survives c (passes hz hzN hM ha hx)).symm.le
  exact SliceKernel.nonneg _ _ _ _

theorem progression {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 1 ≤ m → m ≤ level N →
      ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
      (m.totient:ℝ)*ReflectedCounts.size N m (balanced C N A) ≤
        coeff C * base N * (32*log N) := by
  filter_upwards [weighted_all hc,ClassParameters.levels,range_bound hc,
    eventually_ge_atTop 1] with N hw hv hr hn
  intro he m hm hle A ha
  have hz := hv.1
  let z := levelZ N
  have hz' : z ≤ level N := (le_self_pow₀ hz (by decide : 2 ≠ 0)).trans hv.2.1
  have hzN : z ≤ N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact ((Nat.cast_le.mpr hz').trans hr.2.1).trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ (by exact_mod_cast hn) (by decide)⟩)
  have hg : good N.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  obtain ⟨M,hM⟩ := build hn he z ((good.factors m).union hg)
  let U := atMod N m (balanced C N A)
  let k := (coeffs hM.even hz).kernel M
  let F := fun x a => weighted N m (shift k (T (z^2) m * x)) a
  have low (a : ℕ) (h : a ∈ U) : (m.totient:ℝ) ≤ ∑ x ∈ range m, F x a := by
    have hb := (mem_filter.mp h).1
    have hd := ((mem_at (ha a (mem_core.mp hb).1).le).mp h).2
    refine majorize hm hz hzN hM _ hd ?_
    intro l hl
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hl
    exact ClassProfile.avoids hr.1 hb h₂ (h₁.trans hz')
  have hi (x : ℕ) (_ : x ∈ range m) :
      ∑ a ∈ U, F x a ≤ coeff C * base N * (32*log N)/m := by
    have hsub : U ⊆ balanced C N A := filter_subset _ _
    exact (sum_le_sum_of_subset_of_nonneg (f:=F x) hsub
      (fun _ _ _ => SliceKernel.nonneg _ _ _ _)).trans
      (hw hz m hm hle M hM _ (invariant k (T (z^2) m*x)) A ha)
  have h := sum_le_sum low
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  have hu := h.trans (sum_le_sum hi)
  rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _
    (by exact_mod_cast (show m ≠ 0 by omega) : (m:ℝ) ≠ 0)] at hu
  rw [mul_comm]
  exact hu

end
end AveragedRow
