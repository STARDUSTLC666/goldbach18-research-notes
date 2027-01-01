import GoldbachShiftReserve

/-!
# Discard cells having too few possible displacements
-/

namespace ShiftPlenty
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve RootPacking RootLengths MaskCapacity

def rich (N q : ℕ) (D : Finset ℕ) (a : ℕ) :=
  2 * base N < ((fiber q D (a % q)).card:ℝ) * q

variable {N q : ℕ} {D U : Finset ℕ}

theorem toll : ∀ᶠ N : ℕ in atTop, error N ≤ base N ∧ 2*sqrt N ≤ base N := by
  filter_upwards [ProfileSquares.asymptotics,RareCut.slow 3 2,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 671)] with N hn hs hl
  have hh := hn.2.1
  have he := hn.2.2.1
  change 671 ≤ log N at hl
  constructor
  · have hm := hl.trans (le_mul_of_one_le_right (log_natCast_nonneg _) he)
    unfold error ProfileTransfer.unitError base
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) N)]
  · rw [base,le_div_iff₀ (by positivity)]
    have ht := mul_le_mul_of_nonneg_left hs (sqrt_nonneg (N:ℝ))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at ht
    linarith only [ht,le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) he]

theorem sparse (hq : 0 < q) (hr : room N q U D) (he : error N ≤ base N) :
    ((U.filter fun a => ¬rich N q D a).card:ℝ) ≤ 3 * base N := by
  let Z := (range q).filter fun r => ((fiber q D r).card:ℝ) * q ≤ 2 * base N
  have hf : (U.filter fun a => ¬rich N q D a) = bins q Z U := by
    ext
    simp only [bins,FanResidue.selected,Z,mem_filter,mem_range,Nat.mod_lt _ hq,
      true_and,rich,not_lt]
  rw [hf]
  have hz : (Z.card:ℝ) ≤ q := by exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
  have hd : ((bins q Z D).card:ℝ) ≤ 2 * base N := by
    have ht : (∑ r ∈ Z, ((fiber q D r).card:ℝ)) = (bins q Z D).card := by
      rw [← Nat.cast_sum]
      exact congrArg (Nat.cast (R:=ℝ)) (sum_card_fiberwise_eq_card_filter D Z (fun x => x % q))
    have h := sum_le_sum (s:=Z) (fun r hr => (mem_filter.mp hr).2 :
      ∀ r ∈ Z, ((fiber q D r).card:ℝ) * q ≤ 2 * base N)
    rw [← sum_mul,ht,sum_const,nsmul_eq_mul] at h
    have hb := (show 0 ≤ error N from by
      have := log_natCast_nonneg N
      unfold error ProfileTransfer.unitError
      positivity).trans he
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hq : (0:ℝ)<q)
    exact h.trans ((mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq (mul_comm _ _))
  linarith only [hr Z,he,hd]

theorem joint {p : ℕ} {E : Finset ℕ} (hp : 0 < p) (hq : 0 < q) (he : error N ≤ base N)
    (hr : room N p U D) (hs : room N q U E) (hu : 15*base N < (U.card:ℝ)) :
    ∃ V ⊆ U, 9*base N < (V.card:ℝ) ∧ ∀ a ∈ V, rich N p D a ∧ rich N q E a := by
  let V := U.filter fun a => rich N p D a ∧ rich N q E a
  refine ⟨V,filter_subset _ _,?_,fun _ ha => (mem_filter.mp ha).2⟩
  have h : U \ V ⊆ (U.filter fun a => ¬rich N p D a) ∪ (U.filter fun a => ¬rich N q E a) := by
    intro x hx
    simp only [V,Finset.mem_sdiff,mem_filter,mem_union] at hx ⊢
    tauto
  have hi := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card_sdiff_add_card (s:=U) (t:=V)).trans
    (Nat.add_le_add ((card_le_card h).trans (card_union_le _ _)) le_rfl))
  push_cast at hi
  linarith only [hi,hu,sparse hp hr he,sparse hq hs he]

end
end ShiftPlenty
