import GoldbachTraceCriterion

/-!
# High-conductor pairs after arbitrary deletion of a small exceptional set
-/

namespace TraceTrim
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceGaps TraceTail TraceTwist TraceConductors TraceCompare TraceScale

variable {N : ℕ} [NeZero N]

def allowed (E : Finset (DirichletCharacter ℂ N)) : Prop :=
  E.card * (log N)^7 ≤ (N.totient:ℝ)

def omitSet (η : DirichletCharacter ℂ N) (E : Finset (DirichletCharacter ℂ N)) :=
  (excluded (1 : DirichletCharacter ℂ N) ∪ excluded η) ∪ E

def pairedSum (η : DirichletCharacter ℂ N) (E : Finset (DirichletCharacter ℂ N)) : ℝ :=
  ∑ χ ∈ (high N).filter (fun χ => χ.Odd ∧ χ*η ∈ high N ∧ χ ∉ E),
    (energy χ - energy (χ*η))

theorem trimmed (η : DirichletCharacter ℂ N) (E : Finset (DirichletCharacter ℂ N)) :
    pairedSum η E = ∑ χ ∈ univ \ omitSet η E, difference η χ := by
  have he : (high N).filter (fun χ => χ.Odd ∧ χ*η ∈ high N ∧ χ ∉ E) =
      (univ \ omitSet η E).filter (fun χ => χ.Odd) := by
    ext χ
    simp only [omitSet,excluded,mem_filter,mem_union,Finset.mem_sdiff,mem_univ,true_and,mul_one]
    tauto
  rw [pairedSum,he]
  have hi (χ : DirichletCharacter ℂ N) (hχ : χ ∈ univ \ omitSet η E) :
      difference η χ = if χ.Odd then energy χ - energy (χ*η) else 0 := by
    simp only [omitSet,excluded,mem_union,Finset.mem_sdiff,mem_univ,mem_filter,true_and,
      mul_one,not_or,not_not] at hχ
    simp only [difference,part,ite_eq_left hχ.1.1,ite_eq_left hχ.1.2]
  rw [sum_congr rfl hi,sum_filter]

theorem exception_size : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
    ∀ η : DirichletCharacter ℂ N, ∀ E, allowed E →
    (omitSet η E).card * (log N)^7 ≤ 5 * (N.totient:ℝ) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [TraceRange.savings 1,hg.eventually (eventually_ge_atTop 1)] with N h hl
  intro hz η E hE
  change 1 ≤ log N at hl
  have ht : 0 < DivisorMoments.tau N := Nat.cast_pos.mpr
    (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne N)⟩)
  rw [pow_one] at h
  have hw : (log N)^8 ≤ (N.totient:ℝ) := by
    apply le_of_mul_le_mul_left _ ht
    exact (h.trans (TraceConductors.phi N)).trans_eq (mul_comm _ _)
  have hx := pow_le_pow_right₀ hl (by decide : 7 ≤ 8)
  have ha := (card_union_le (excluded (1 : DirichletCharacter ℂ N) ∪ excluded η) E).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (count _) (count _))) le_rfl)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hc
  unfold omitSet
  unfold allowed at hE
  have hp := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) (low N).card)).trans (size_phi N)
  linarith only [hp,hE,hx.trans hw,mul_le_mul_of_nonneg_right hc (pow_nonneg (log_natCast_nonneg N) 7)]

theorem diff_bound (hb : bounded N) (η χ : DirichletCharacter ℂ N) :
    |difference η χ| ≤ (N:ℝ) * (log N)^6 := by
  have h (ψ : DirichletCharacter ℂ N) : part ψ ≤ (N:ℝ) * (log N)^6 := by
    unfold part
    split
    next hψ =>
      exact (pow_le_pow_left₀ (norm_nonneg _) (hb ψ (mem_sdiff.mp hψ).1) 2).trans_eq
        (TraceTail.square N)
    positivity
  rw [difference]
  split
  · exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (TraceTwist.nonneg _)).trans (h χ),
       (sub_le_self _ (TraceTwist.nonneg _)).trans (h (χ*η))⟩
  rw [abs_zero]
  positivity

theorem stable : ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), bounded N →
    ∀ η : DirichletCharacter ℂ N, η.Odd → ∀ E, allowed E →
    |bulk N - pairedSum η E| ≤ 5 * N.totient * ((N:ℝ)/log N) := by
  filter_upwards [exception_size,eventually_gt_atTop 1] with N h hn
  intro hz hb η ho E hE
  have hs : pairedSum η E + ∑ χ ∈ omitSet η E, difference η χ = bulk N := by
    rw [trimmed,sum_sdiff (subset_univ _),identity hn ho]
  rw [← hs,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (s:=omitSet η E) (fun χ _ => diff_bound hb η χ)).trans ?_)
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right (h hz η E hE) (Nat.cast_nonneg (α:=ℝ) N)]

end
end TraceTrim
