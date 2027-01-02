import GoldbachPolarVotes

/-!
# An explicit bound using one signed test and any set of principal moduli
-/

namespace PolarScreen
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix PolarWalk PolarApprox PolarVotes

def leftOver (N : ℕ) (D Q : Finset ℕ) :=
  (pool N D).filter fun i => ∀ q ∈ Q, i.Coprime q

def allowance (C : ℝ) (N : ℕ) (D Q : Finset ℕ) (g : ℕ → ℝ) :=
  reward N (leftOver N D Q) g + (∑ q ∈ Q, ((SignalLift.losses q D).card:ℝ)) +
    (Q.card+1:ℝ) * tolerance C N

variable {N : ℕ} {D A Q : Finset ℕ} {C : ℝ} {g : ℕ → ℝ}

theorem debit (hs : Shape N D A) (ht : Tests C N D A) (hq : Q ⊆ RootLengths.moduli N) :
    ((A \ (A ∩ leftOver N D Q)).card:ℝ) ≤
      (∑ q ∈ Q, ((SignalLift.losses q D).card:ℝ)) + Q.card * tolerance C N := by
  have hi : A \ (A ∩ leftOver N D Q) ⊆ Q.biUnion (fun q => SignalLift.losses q A) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    have hu := (PolarDomain.split hs).2.1 ha
    by_contra hn
    apply hb
    refine mem_inter.mpr ⟨ha,mem_filter.mpr ⟨hu,?_⟩⟩
    exact fun q hq => Classical.byContradiction fun he => hn (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨ha,he⟩⟩)
  have hh (q : ℕ) (h : q ∈ Q) :
      ((SignalLift.losses q A).card:ℝ) ≤ (SignalLift.losses q D).card + tolerance C N := by
    obtain ⟨hp,hv⟩ := RootLengths.valid (hq h)
    have : NeZero q := ⟨Nat.ne_of_gt hp⟩
    have he : gap q A D ≤ tolerance C N := ht q 1 hv
    rw [FanFactor.gap_formula q hs.2.2.1] at he
    linarith only [(abs_le.mp he).1]
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hi).trans card_biUnion_le)
  rw [Nat.cast_sum] at hu
  refine hu.trans ((sum_le_sum hh).trans_eq ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]

theorem signed (hs : Shape N D A) (ht : Tests C N D A) (hq : Q ⊆ RootLengths.moduli N)
    (hg : g ∈ atoms N) : (∑ i ∈ D, g i) ≤ allowance C N D Q g := by
  let V := A ∩ leftOver N D Q
  have hT : 0 ≤ tolerance C N := by
    unfold tolerance
    have := Real.log_natCast_nonneg N
    positivity
  have h₁ : ∑ i ∈ D, g i ≤ (∑ i ∈ A, g i) + tolerance C N := by
    refine PolarVotes.atomic hT hg ?_
    intro z hz
    obtain ⟨q,hq,χ,rfl⟩ := PolarFamily.extract hz
    have : NeZero q := ⟨Nat.ne_of_gt (RootLengths.valid hq).1⟩
    rw [norm_sub_rev]
    exact ht q χ (RootLengths.valid hq).2
  have h₂ : ∑ i ∈ V, g i ≤ reward N (leftOver N D Q) g :=
    (sum_le_sum (fun _ _ => le_max_right _ _)).trans
      (QuotaMirror.pick hs inter_subset_left inter_subset_right (z:=PolarPrize.positive g)
        (fun _ => le_max_left _ _))
  have h₃ : ∑ i ∈ A \ V, g i ≤ ((A \ V).card:ℝ) := by
    simpa using sum_le_sum (s:=A \ V) (fun i _ => (abs_le.mp (PolarMix.bounded hg i)).2)
  have h₄ := h₃.trans (debit hs ht hq)
  have he := sum_sdiff (show V ⊆ A from inter_subset_left) (f:=g)
  unfold allowance
  linarith only [h₁,h₂,h₄,he]

theorem cardinality (hs : Shape N D A) (ht : Tests C N D A) (hq : Q ⊆ RootLengths.moduli N)
    (hg : g ∈ atoms N) :
    (D.card:ℝ) ≤ allowance C N D Q g + ∑ i ∈ D, (1 - g i) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [signed hs ht hq hg]

end
end PolarScreen
