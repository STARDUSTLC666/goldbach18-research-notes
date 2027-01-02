import GoldbachPolarLength

/-!
# A bounded constant suffices even when there are fewer than K available pairs
-/

namespace PolarClip
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix

variable {N : ℕ} {D U : Finset ℕ} {B : ℝ} {h : ℕ → ℝ}

theorem endpoints (hh : mixture N h) (hu : U ⊆ range N) :
    -(N:ℝ) ≤ ∑ i ∈ U, h i ∧ ∑ i ∈ U, h i ≤ N := by
  have hp := abs_sum_le_sum_abs h U
  have hx := sum_le_sum (s:=U) fun i _ => hh.1 i
  rw [sum_const,nsmul_eq_mul,mul_one] at hx
  exact abs_le.mp ((hp.trans hx).trans
    (Nat.cast_le.mpr ((card_le_card hu).trans_eq (card_range _))))

theorem clamp (ht : 0 < B) (hb : B ≤ N) (hd : ready N D)
    (hw : ¬Fractional N D B) :
    ∃ a : ℝ, |a| ≤ 3*N ∧ ∃ g : ℕ → ℝ, mixture N g ∧
      ∀ A : Finset ℕ, Legal N (pool N D) A →
        (∑ i ∈ A, (a + g i)) + B/2 < ∑ i ∈ D, (a + g i) := by
  obtain ⟨a,g,hh,hs⟩ := PolarNormalize.separate ht hw
  have hn : (1:ℝ) ≤ N := by exact_mod_cast
    (show 1 ≤ N from Nat.succ_le_of_lt (Nat.cast_pos.mp (ht.trans_le hb)))
  have ha : -1 ≤ a := by
    by_contra! h
    have hp := hs ∅ ⟨empty_subset _,by simp⟩
    rw [sum_empty] at hp
    have hz : ∑ i ∈ D, (a+g i) ≤ 0 := sum_nonpos fun i _ => by
      linarith only [h,(abs_le.mp (hh.1 i)).2]
    linarith only [hp,hz,ht]
  by_cases hy : a ≤ 3*N
  · exact ⟨a,abs_le.mpr ⟨by linarith,hy⟩,g,hh,hs⟩
  refine ⟨3*N,(abs_of_nonneg (by positivity)).le,g,hh,?_⟩
  intro A hv
  have h₁ := hs A hv
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h₁ ⊢
  rcases lt_or_ge A.card D.card with h|h
  · have he : (A.card:ℝ) + 1 ≤ D.card := by exact_mod_cast h
    have hl := (endpoints hh (show D ⊆ range N from fun i hi =>
      mem_range.mpr (hd.1 i hi).2)).1
    have hu := (endpoints hh (hv.1.trans (filter_subset _ _))).2
    linarith only [ht,hb,hl,hu,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) N)]
  have he : (D.card:ℝ) ≤ A.card := by exact_mod_cast h
  linarith only [h₁,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (not_le.mp hy).le)]

end
end PolarClip
