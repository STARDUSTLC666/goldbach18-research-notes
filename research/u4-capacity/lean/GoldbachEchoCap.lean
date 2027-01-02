import GoldbachEchoFinal

/-!
# Principal character bounds combined with complement orbits
-/

namespace EchoCap
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open WholeEnergy

def candidates (N : ℕ) (Q : Finset ℕ) :=
  (Ioo 1 N).filter fun x => ¬x.Prime ∧ x+x ≠ N ∧ ∀ q ∈ Q, x.Coprime q

def key (N x : ℕ) := min x (N-x)
def slots (N : ℕ) (Q : Finset ℕ) := (candidates N Q).image (key N)

variable {N q : ℕ} {D A Q : Finset ℕ} {C : ℝ}

theorem injection (hs : Shape N D A) : Set.InjOn (key N) ↑A := by
  intro x hx y hy h
  have h₁ := (hs.2.1 x hx).2.1
  have h₂ := (hs.2.1 y hy).2.1
  have hn := hs.2.2.2 x (mem_union_right _ hx) y (mem_union_right _ hy)
  unfold key at h
  omega

theorem slot_bound (hs : Shape N D A) (Q : Finset ℕ) :
    A.card ≤ (slots N Q).card + ∑ q ∈ Q, (badSet q A).card := by
  let U := A ∩ candidates N Q
  have hu : U.card ≤ (slots N Q).card := by
    apply card_le_card_of_injOn (key N)
    · exact fun x hx => mem_image.mpr ⟨x,(mem_inter.mp hx).2,rfl⟩
    exact (injection hs).mono (show (U : Set ℕ) ⊆ A from fun _ h => (mem_inter.mp h).1)
  have hi : A ⊆ U ∪ Q.biUnion (fun q => badSet q A) := by
    intro x hx
    by_cases h : ∀ q ∈ Q, x.Coprime q
    · obtain ⟨hl,hr,hpr⟩ := hs.2.1 x hx
      have hn := hs.2.2.2 x (mem_union_right _ hx) x (mem_union_right _ hx)
      exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨hl,hr⟩,hpr,hn,h⟩⟩)
    push Not at h
    obtain ⟨q,hq,hh⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hx,hh⟩⟩)
  exact (card_le_card hi).trans ((card_union_le _ _).trans (Nat.add_le_add hu card_biUnion_le))

theorem surcharge (hs : Shape N D A) (ht : Tests C N D A)
    (hp : 0 < q) (hr : (q:ℝ) ≤ sqrt N) :
    ((badSet q A).card:ℝ) ≤ (q.primeFactors.card:ℝ) + tolerance C N := by
  have : NeZero q := ⟨hp.ne'⟩
  have hu : badSet q D ⊆ q.primeFactors := by
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    have h := (hs.1 x hx).1
    exact Nat.mem_primeFactors.mpr ⟨h,Classical.byContradiction fun hd => hc (h.coprime_iff_not_dvd.mpr hd),hp.ne'⟩
  have hv := ht q 1 hr
  rw [WholeEnergy.principal,WholeEnergy.principal,hs.2.2.1,sub_sub_sub_cancel_left] at hv
  have he : ‖((badSet q D).card:ℂ) - (badSet q A).card‖ =
      |((badSet q D).card:ℝ) - (badSet q A).card| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    rfl
  rw [he,abs_le] at hv
  linarith only [hv.1,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hu)]

theorem capacity (hs : Shape N D A) (ht : Tests C N D A)
    (hq : ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ sqrt N) :
    (D.card:ℝ) ≤ (slots N Q).card +
      ((∑ q ∈ Q, q.primeFactors.card:ℕ):ℝ) + Q.card*tolerance C N := by
  have he := Nat.cast_le (α:=ℝ) |>.mpr (slot_bound hs Q)
  rw [Nat.cast_add,Nat.cast_sum] at he
  have hu := sum_le_sum fun q h => surcharge hs ht (hq q h).1 (hq q h).2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
  rw [hs.2.2.1,Nat.cast_sum]
  linarith only [he,hu]

end
end EchoCap
