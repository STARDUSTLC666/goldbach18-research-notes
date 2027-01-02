import GoldbachPrismMass
import GoldbachPrismRows

/-!
# Sum the centered coordinates at every squarefree level simultaneously
-/

namespace PrismLift
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismMass PrismRows

def levels (R : ℕ) := (Icc 1 R).filter Squarefree

def load (S : Finset ℕ) (R : ℕ) :=
  ∑ t ∈ levels R, (t.totient:ℝ) * centeredEnergy S unitSet t

def clean (Q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ p : ℕ, p.Prime → p ≤ Q → ¬p ∣ a

def term (S : Finset ℕ) (q t : ℕ) :=
  (t:ℝ) * centeredEnergy S unitSet t * primeProduct (supportRatio unitSet) (q/t)

variable {Q R Z : ℕ} {S : Finset ℕ}

theorem load_nonneg (S : Finset ℕ) (R : ℕ) : 0 ≤ load S R :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (centeredEnergy_nonneg _ _ _)

theorem first (hs : S.Nonempty) (hr : 1 ≤ R) : 1 ≤ load S R := by
  have h₁ : 1 ∈ levels R := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr⟩,squarefree_one⟩
  have h := single_le_sum (f:=fun t : ℕ => (t.totient:ℝ) * centeredEnergy S unitSet t)
    (fun t _ => mul_nonneg (Nat.cast_nonneg _) (centeredEnergy_nonneg _ _ _)) h₁
  simpa [load,centeredEnergy_one _ hs] using h

theorem expansion (h : clean Q S) {q : ℕ} (hq : q ∈ levels Q) :
    primitiveEnergy S q = ∑ t ∈ q.divisors, term S q t := by
  obtain ⟨hm,hs⟩ := mem_filter.mp hq
  apply primitiveEnergy_centered_expansion _ _ hs
  intro a ha p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have : NeZero p := ⟨hpr.ne_zero⟩
  rw [PrismMass.mem,Ne,ZMod.natCast_eq_zero_iff]
  exact h a ha p hpr ((Nat.le_of_dvd (mem_Icc.mp hm).1 hd).trans (mem_Icc.mp hm).2)

theorem inject (h : clean Q S) (hr : R*Z ≤ Q) :
    (∑ t ∈ levels R, ∑ u ∈ completions Z t, term S (t*u) t) ≤
      ∑ q ∈ levels Q, primitiveEnergy S q := by
  let F : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1*x.2,x.1⟩
  rw [sum_congr rfl (fun q hq => expansion h hq),
    sum_sigma' (levels R) (completions Z),sum_sigma' (levels Q) Nat.divisors]
  refine sum_le_sum_of_injOn F ?_ (image_subset_iff.mpr ?_) (fun _ _ => le_rfl) ?_
  · rintro ⟨t,u⟩ hu ⟨v,w⟩ hw he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun i : Σ _ : ℕ, ℕ => i.2) he
    change t*u=v*w at h₁
    change t=v at h₂
    subst v
    have ht : 1 ≤ t := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hu).1).1).1
    rw [Nat.eq_of_mul_eq_mul_left ht h₁]
  · rintro ⟨t,u⟩ hu
    obtain ⟨ht,hu⟩ := mem_sigma.mp hu
    obtain ⟨hm,hs⟩ := mem_filter.mp ht
    obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp hm
    obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp (mem_filter.mp hu).1
    have hp := Nat.mul_pos ht₁ hu₁
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hp,(Nat.mul_le_mul ht₂ hu₂).trans hr⟩,completion_mul_squarefree hs hu⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp.ne'⟩⟩
  intro i _ _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (centeredEnergy_nonneg _ _ _))
    (ratio_pos _).le

theorem budget (h : clean Q S) (hr : R*Z ≤ Q) :
    (S.card:ℝ)^2 * load S R * log ((Z:ℝ)+1) ≤ PrismRows.total Q S := by
  have hh (t : ℕ) (ht : t ∈ levels R) :
      (t.totient:ℝ) * centeredEnergy S unitSet t * log ((Z:ℝ)+1) ≤
      ∑ u ∈ completions Z t, term S (t*u) t := by
    have hp := (mem_Icc.mp (mem_filter.mp ht).1).1
    have hu := amplify (mem_filter.mp ht).2 Z
    unfold term
    simp only [Nat.mul_div_cancel_left _ hp,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_right hu (centeredEnergy_nonneg S unitSet t)]
  have hv := (sum_le_sum hh).trans ((inject h hr).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => primitiveEnergy_nonneg _ _)))
  rw [← sum_mul] at hv
  rw [PrismRows.total,mul_assoc]
  unfold energy
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

end
end PrismLift
