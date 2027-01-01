import GoldbachTraceReflection
import GoldbachPsi
import GoldbachRareCut

/-!
# The von Mangoldt transform, its principal term and the reflected prime-power error
-/

namespace TraceMangoldt
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_apply_prime)
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection PrimeFamilies TruncatedProducts

variable {N : ℕ}

theorem transform (hN : 1 < N) (χ : DirichletCharacter ℂ N) :
    coeff χ (fun n => Λ n) = PsiBlock.psi N χ := by
  rw [PsiBlock.psi,Nat.floor_natCast,coeff]
  have hi : points N ⊆ Icc 1 N := fun _ hn =>
    mem_Icc.mpr ⟨(inside hn).1,(inside hn).2.1.le⟩
  refine sum_subset hi fun n hn hf => ?_
  have hnc : ¬ n.Coprime N := by
    intro h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    rcases h₂.eq_or_lt with he|he
    · rw [he,Nat.coprime_self] at h
      omega
    exact hf (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,h⟩)
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n N).mp hnc),zero_mul]

def main (N : ℕ) := ∑ n ∈ points N, Λ n
def joint (N : ℕ) := reflected N (fun n => Λ n)
def score (χ : DirichletCharacter ℂ N) := signed χ (fun n => Λ n)

theorem principal (N : ℕ) : ‖coeff (1 : DirichletCharacter ℂ N) (fun n => Λ n)‖ = main N := by
  have he : coeff (1 : DirichletCharacter ℂ N) (fun n => Λ n) = (main N:ℂ) := by
    rw [coeff,main,Complex.ofReal_sum]
    apply sum_congr rfl
    intro n hn
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr (inside hn).2.2),one_mul]
  have hp : 0 ≤ main N := sum_nonneg fun _ _ => vonMangoldt_nonneg
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]

theorem balance [NeZero N] :
    (∑ χ ∈ other N, score χ) + N.totient * joint N = (main N)^2 := by
  have h := parity (N:=N) (fun n => Λ n)
  rw [principal] at h
  exact h

theorem base_lower (hn : 1 ≤ N) :
    PrimeWindow.theta N ≤ main N + log N := by
  let S := N.primesLE.filter (fun p => p.Coprime N)
  have h₁ : S ⊆ points N := by
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    have hne : p ≠ N := by
      intro he
      rw [← he,Nat.coprime_self] at hc
      exact h₂.ne_one hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₂.pos,by omega⟩,hc⟩
  have h₂ : N.primesLE \ S ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    have hpr := (Nat.mem_primesLE.mp ha).2
    have hc : ¬p.Coprime N := fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    exact Nat.mem_primeFactors.mpr ⟨hpr,not_not.mp (mt hpr.coprime_iff_not_dvd.mpr hc),by omega⟩
  have hr : ∑ p ∈ S, log p ≤ main N := by
    refine le_trans (le_of_eq (sum_congr rfl (g:=fun p => Λ p) ?_))
      (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => vonMangoldt_nonneg))
    exact fun p hp => (vonMangoldt_apply_prime (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).symm
  have hf : ∑ p ∈ N.primesLE \ S, log p ≤ log N := by
    refine (sum_le_sum_of_subset_of_nonneg h₂ (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
    rw [← log_value (good.factors N)]
    exact Real.log_le_log (Nat.cast_pos.mpr (good.factors N).pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N)))
  rw [PrimeWindow.theta,← sum_sdiff (show S ⊆ N.primesLE from filter_subset _ _)]
  linarith only [hr,hf]

theorem joint_bounds (N : ℕ) : 0 ≤ joint N ∧ joint N ≤ RarePowers.weighted N := by
  unfold joint reflected RarePowers.weighted points
  constructor
  · apply sum_nonneg
    intro n _
    positivity
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro n _ _
  positivity

end
end TraceMangoldt
