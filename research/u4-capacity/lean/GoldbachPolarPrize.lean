import GoldbachPolarDomain

/-!
# A closed formula for the best signed reward on complementary pairs
-/

namespace PolarPrize
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain QuotaMirror

def positive (g : ℕ → ℝ) (i : ℕ) := max 0 (g i)
def chosen (N : ℕ) (U : Finset ℕ) (g : ℕ → ℝ) :=
  (best N U (positive g)).filter fun i => 0 < g i
def reward (N : ℕ) (U : Finset ℕ) (g : ℕ → ℝ) := prize N U (positive g)

variable {N : ℕ} {D A U : Finset ℕ} {x : ℕ → ℝ}

theorem legal (N : ℕ) (U : Finset ℕ) (g : ℕ → ℝ) : Legal N U (chosen N U g) := by
  constructor
  · exact (filter_subset _ _).trans (filter_subset _ _)
  intro i hi j hj he
  obtain ⟨ui,hn,h₁⟩ := mem_filter.mp (mem_filter.mp hi).1
  obtain ⟨uj,_,h₂⟩ := mem_filter.mp (mem_filter.mp hj).1
  unfold wins at h₁ h₂
  rw [show N-i = j by omega] at h₁
  rw [show N-j = i by omega] at h₂
  rcases h₁ with ht|ht|⟨ht,lt⟩
  · exact ht uj
  · rcases h₂ with hh|hh|⟨hh,_⟩
    · exact hh ui
    · exact lt_asymm ht hh
    · exact ht.ne hh.symm
  rcases h₂ with hh|hh|⟨_,hl⟩
  · exact hh ui
  · exact hh.ne ht.symm
  omega

theorem gain (N : ℕ) (U : Finset ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ chosen N U g, g i = reward N U g := by
  rw [chosen,sum_filter,reward,prize]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 < g i
  · simp [positive,h,max_eq_right h.le]
  simp [positive,h,max_eq_left (not_lt.mp h)]

theorem support (hs : Shape N D A) (hu : A ⊆ U) (g : ℕ → ℝ) :
    ∑ i ∈ A, g i ≤ reward N U g :=
  (sum_le_sum (fun _ _ => le_max_right _ _)).trans
    (QuotaMirror.pick hs (Subset.refl _) hu (z:=positive g) (fun _ => le_max_left _ _))

theorem linear_rule (N : ℕ) (U : Finset ℕ) (g : ℕ → ℝ) :
    eitherWay N U (fun v => -testSum U v g) := by
  intro v _ i hi j hj hn
  rcases le_total (g j) (g i) with h|h
  · left
    intro d hd _
    dsimp only
    rw [PolarStep.linear hi hj hn]
    exact neg_le_neg (le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr h)))
  right
  intro d hd _
  dsimp only
  rw [PolarStep.linear hj hi hn.symm]
  exact neg_le_neg (le_add_of_nonneg_right (mul_nonneg hd.le (sub_nonneg.mpr h)))

theorem relaxed (hd : ready N D) (hv : Valid N (pool N D) x)
    (hw : weight (pool N D) x = D.card) (g : ℕ → ℝ) :
    testSum (pool N D) x g ≤ reward N (pool N D) g := by
  obtain ⟨y,hy,hk,hi,hq⟩ := finish (proper N D) (linear_rule N _ g) hv hw
  have hu := PolarRound.separate hy
  have hs := assemble hd ⟨filter_subset _ _,hu⟩
    (Nat.cast_injective (R:=ℝ) ((PolarRound.size hi).symm.trans hk))
  exact (neg_le_neg_iff.mp hq).trans
    ((PolarRound.select hi g).le.trans (support hs (filter_subset _ _) g))

end
end PolarPrize
