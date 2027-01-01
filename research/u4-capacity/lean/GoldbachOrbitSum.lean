import GoldbachOrbitCount

/-!
# Mixed moments on one orbit and their diagonal approximation
-/

namespace OrbitSum
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TraceReflection SignalProject OrbitGroup OrbitSplit OrbitCount
variable {N m : ℕ} [NeZero N] [NeZero m]

def row (N : ℕ) (D A : Finset ℕ) (χ : DirichletCharacter ℂ N) :=
  (conj (test χ (original N)) * wave D A χ).re

def total (b : Bool) (T : Finset (DirichletCharacter ℂ N)) (D A : Finset ℕ) :=
  2 * ∑ χ ∈ T.filter (mode b), row N D A χ

def lane (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (U : Finset ℕ) :=
  2 * ∑ χ ∈ (family hd ξ).filter (mode b), (conj (test χ (original N)) * test χ U).re

omit [NeZero m] in
theorem difference (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (D A : Finset ℕ) :
    total b (family hd ξ) D A = lane b hd ξ D - lane b hd ξ A := by
  unfold total row wave lane
  simp_rw [mul_sub,Complex.sub_re,sum_sub_distrib]
  ring

omit [NeZero m] in
theorem expand (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (U : Finset ℕ) :
    lane b hd ξ U = ∑ a ∈ U ×ˢ SignalPrime.primes N, pair b hd ξ a.2 a.1 := by
  let P := SignalPrime.primes N
  have h (χ : DirichletCharacter ℂ N) :
      (conj (test χ (original N)) * test χ U).re =
        ∑ a ∈ U ×ˢ P, (χ (a.2:ZMod N)⁻¹ * χ (a.1:ZMod N)).re := by
    rw [← SignalPrime.restricted,test,test,map_sum,mul_sum,Complex.re_sum,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul,Complex.re_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [TraceReflection.inverse _ (inside (SignalPrime.inside_primes hp)).2.2]
  unfold lane pair
  simp_rw [h]
  rw [sum_comm,← mul_sum]

omit [NeZero m] [NeZero N] in
theorem main_term (N m : ℕ) (U : Finset ℕ) :
    ∑ a ∈ U ×ˢ SignalPrime.primes N, (if a.2=a.1 then (m.totient:ℝ) else 0) =
      m.totient * ((U ∩ SignalPrime.primes N).card:ℝ) := by
  rw [sum_product]
  simp only [sum_ite_eq',← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem approximate (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N) (U : Finset ℕ) :
    |lane b hd ξ U - m.totient * ((U ∩ SignalPrime.primes N).card:ℝ)| ≤
      2 * m.totient * ((cross N m U).card:ℝ) := by
  rw [expand,← main_term,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (s:=U ×ˢ SignalPrime.primes N) (fun a ha =>
      single b hd ξ (SignalPrime.inside_primes (mem_product.mp ha).2) a.1)).trans ?_)
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro a ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  obtain ⟨hu,hp⟩ := mem_product.mp ha
  obtain ⟨hx,hpr⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_filter.mpr
    ⟨mem_Ioo.mpr ⟨hpr.one_lt,(inside hx).2.1⟩,hpr⟩⟩,hc⟩

theorem two (b : Bool) (hd : m ∣ N) (ξ : DirichletCharacter ℂ N)
    {D A : Finset ℕ} (hs : Shape N D A) :
    |total b (family hd ξ) D A - m.totient * ((D ∩ SignalPrime.primes N).card:ℝ)| ≤
      2 * m.totient * (((cross N m D).card:ℝ) + (cross N m A).card) := by
  have he : A ∩ SignalPrime.primes N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨ha,hp⟩ := mem_inter.mp hn
    exact (hs.2.1 n ha).2.2 (mem_filter.mp hp).2
  have ha := approximate b hd ξ A
  rw [he,card_empty,Nat.cast_zero,mul_zero,sub_zero] at ha
  rw [difference,sub_right_comm,mul_add]
  exact (abs_sub _ _).trans (add_le_add (approximate b hd ξ D) ha)

end
end OrbitSum
