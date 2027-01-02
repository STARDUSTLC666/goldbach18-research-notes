import GoldbachPolarEdge

/-!
# An exact finite alternative with a computable support function
-/

namespace PolarDual
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge

def Wins (N : ℕ) (D : Finset ℕ) (T a : ℝ) (w : Values N) : Prop :=
  reward N (pool N D) (poly a w) + T * PolarForm.price w < ∑ i ∈ D, poly a w i

def Certificate (N : ℕ) (D : Finset ℕ) (T : ℝ) : Prop :=
  ∃ a : ℝ, ∃ w : Values N, Wins N D T a w

variable {N : ℕ} {D A U : Finset ℕ} {T : ℝ}

theorem available (h : Legal N (pool N D) A) : dataVec N A ∈ body N D := by
  refine ⟨bit A,legal_bit h,?_⟩
  unfold PolarSpace.measure dataVec bit
  simp only [ite_smul,one_smul,zero_smul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h.1]

theorem exists_of_absent (ht : 0 ≤ T) (h : ¬Fractional N D T) : Certificate N D T := by
  have hc : Convex ℝ (box N D T) :=
    Convex.prod (convex_singleton _) (convex_closedBall _ _)
  have hl : IsClosed (box N D T) := isClosed_singleton.prod Metric.isClosed_closedBall
  obtain ⟨f,u,v,hu,huv,hv⟩ :=
    geometric_hahn_banach_compact_closed (PolarSpace.convex N D)
      (PolarSpace.compact N D) hc hl (absent h)
  let g := poly (f (atom N)) (coef f)
  have hs := hu _ (available (D:=D) (PolarPrize.legal N (pool N D) g))
  have hr := hv _ (inside ht D (coef f))
  rw [on_set] at hs
  rw [boundary] at hr
  refine ⟨f (atom N),coef f,?_⟩
  unfold Wins
  rw [← lt_sub_iff_add_lt,← gain]
  exact hs.trans (huv.trans hr)

theorem no_margin (hd : ready N D) (hh : Fractional N D T) (a : ℝ) (w : Values N) :
    ∑ i ∈ D, poly a w i ≤ reward N (pool N D) (poly a w) + T * PolarForm.price w := by
  obtain ⟨x,hx,hw,ht⟩ := hh
  have hc (i : Coord N) :
      (conj (w i)*total D i.val).re ≤
      (conj (w i)*dot (pool N D) x i.val).re + T*‖w i‖ := by
    have h := PolarEdge.charge (T:=T) (z:=w i)
      (a:=total D i.val-dot (pool N D) x i.val) (by rw [norm_sub_rev];exact ht _ i.property)
    rw [mul_sub,Complex.sub_re] at h
    linarith only [h]
  refine le_trans ?_ (add_le_add (relaxed hd hx hw (poly a w)) le_rfl)
  rw [eval_set,eval_relaxed,hw,PolarForm.price,mul_sum,add_assoc,← sum_add_distrib]
  exact add_le_add le_rfl (sum_le_sum fun i _ => hc i)

theorem alternative (hd : ready N D) (ht : 0 ≤ T) :
    Certificate N D T ↔ ¬Fractional N D T := by
  refine ⟨?_,exists_of_absent ht⟩
  rintro ⟨a,w,h⟩ hf
  exact h.not_ge (no_margin hd hf a w)

end
end PolarDual
