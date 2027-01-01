import GoldbachTraceTwist

/-!
# Quantifying how many pairs have unequal strengths for every choice of twist
-/

namespace TraceGaps
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceTwist TraceConductors TraceTail TraceReflection TraceMangoldt

variable {N : ℕ} [NeZero N]

def separated (η : DirichletCharacter ℂ N) :=
  (high N).filter fun χ => χ.Odd ∧ χ*η ∈ high N ∧
    (N:ℝ)/4 < energy χ - energy (χ*η)

def excluded (η : DirichletCharacter ℂ N) :=
  univ.filter fun χ => χ*η ∉ high N

theorem count (η : DirichletCharacter ℂ N) : (excluded η).card ≤ (low N).card + 1 := by
  have hv : (excluded η).card ≤ (insert 1 (low N)).card := by
    refine card_le_card_of_injOn (fun χ => χ*η) ?_
      (fun _ _ _ _ hh => mul_right_cancel hh)
    intro χ hχ
    have h := (mem_filter.mp hχ).2
    by_cases he : χ*η=1
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (by
      by_contra hf
      exact h (mem_sdiff.mpr ⟨mem_erase.mpr ⟨he,mem_univ _⟩,hf⟩)))
  exact hv.trans (card_insert_le _ _)

def bounded (N : ℕ) [NeZero N] : Prop :=
  ∀ χ ∈ other N, ‖PsiBlock.psi N χ‖ ≤ ceiling N

theorem individual (hc : bounded N) (η χ : DirichletCharacter ℂ N) :
    difference η χ ≤ (N:ℝ)/4 +
      if χ ∈ separated η ∪ excluded η then (N:ℝ) * (log N)^6 else 0 := by
  split
  · have h : part χ ≤ (N:ℝ) * (log N)^6 := by
      unfold part
      split
      next hχ =>
        have hv : χ ∈ other N := (mem_sdiff.mp hχ).1
        exact (pow_le_pow_left₀ (norm_nonneg _) (hc χ hv) 2).trans_eq (TraceTail.square N)
      positivity
    rw [difference]
    split
    · linarith only [h,TraceTwist.nonneg (χ*η),Nat.cast_nonneg (α:=ℝ) N]
    positivity
  next hf =>
    rw [add_zero,difference]
    split
    next ho =>
      by_cases h : χ ∈ high N
      · have ht : χ*η ∈ high N := by
          by_contra hu
          exact hf (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hu⟩))
        rw [part,part,ite_eq_left h,ite_eq_left ht]
        exact le_of_not_gt fun hv => hf (mem_union_left _
          (mem_filter.mpr ⟨h,ho,ht,hv⟩))
      rw [part,ite_eq_right h]
      linarith only [TraceTwist.nonneg (χ*η),Nat.cast_nonneg (α:=ℝ) N]
    positivity

theorem upper (hn : 1 < N) (hc : bounded N) {η : DirichletCharacter ℂ N}
    (hη : η.Odd) :
    bulk N ≤ (N:ℝ)^2/4 + ((separated η).card + (low N).card + (1:ℝ)) * (N*(log N)^6) := by
  rw [← identity hn hη]
  refine (sum_le_sum (s:=univ) (fun χ _ => individual hc η χ)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  have hφ : Fintype.card (DirichletCharacter ℂ N) ≤ N := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    exact Nat.totient_le _
  refine add_le_add ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hφ)
    (by positivity : 0 ≤ (N:ℝ)/4)).trans_eq (by ring)) ?_
  have ht := (card_union_le (separated η) (excluded η)).trans (Nat.add_le_add_left (count η) _)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hh
  rw [← add_assoc] at hh
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end
end TraceGaps
