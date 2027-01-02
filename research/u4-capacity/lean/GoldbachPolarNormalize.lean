import GoldbachPolarMix

/-!
# Uniform separation before discretizing the coefficients
-/

namespace PolarNormalize
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix

variable {N : ℕ} {D : Finset ℕ} {T : ℝ}

theorem separate (ht : 0 < T) (h : ¬Fractional N D T) :
    ∃ a : ℝ, ∃ g : ℕ → ℝ, mixture N g ∧
      ∀ A : Finset ℕ, Legal N (pool N D) A →
        (∑ i ∈ A, (a + g i)) + T/2 < ∑ i ∈ D, (a + g i) := by
  have hc : Convex ℝ (box N D T) :=
    Convex.prod (convex_singleton _) (convex_closedBall _ _)
  have hl : IsClosed (box N D T) := isClosed_singleton.prod Metric.isClosed_closedBall
  obtain ⟨f,u,v,hu,huv,hv⟩ :=
    geometric_hahn_banach_compact_closed (PolarSpace.convex N D)
      (PolarSpace.compact N D) hc hl (absent h)
  let p := PolarForm.price (coef f)
  have hp : 0 ≤ p := sum_nonneg fun _ _ => norm_nonneg _
  let c := 2*p + (v-u)/T
  have he : 2*p < c := lt_add_of_pos_right _ (div_pos (sub_pos.mpr huv) ht)
  have h₀ : 0 < c := lt_of_le_of_lt (by positivity) he
  have hr := hv _ (inside ht.le D (coef f))
  rw [boundary] at hr
  let a := f (atom N)
  refine ⟨a/c,_,normalized (coef f) h₀ he.le,?_⟩
  intro A ha
  have hs := hu _ (available ha)
  rw [on_set] at hs
  have e (U : Finset ℕ) :
      (∑ i ∈ U, (a/c + poly 0 (coef f) i/c)) = (∑ i ∈ U, poly a (coef f) i)/c := by
    rw [sum_div]
    exact sum_congr rfl fun i _ => by simp [poly,form,mark,add_div]
  rw [e,e,← lt_sub_iff_add_lt',← sub_div,lt_div_iff₀ h₀]
  have hm : T/2*c = T*p+(v-u)/2 := by unfold c;field_simp
  rw [hm]
  unfold a p
  linarith only [hr,huv,hs]

end
end PolarNormalize
