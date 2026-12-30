import GoldbachFocus

/-!
# Use a finite family at every stage of polynomial weighting
-/

namespace Focus
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests LocalStrip
  RestrictedStock NarrowLayers FineScale PairedBound CharacterTransfer ResidueSwap
  SwapAveraging SemiprimeReduction ShortStock TwistBoost
open scoped Classical
noncomputable section

theorem avg_step {N : ℕ} {P : Finset ℕ} (hp : 0 < P.card)
    {B E : ℝ} {j : ℕ} (hP : ∀ p ∈ P, 1 ≤ p ∧ N.Coprime p ∧ (p:ℝ) ≤ B)
    {A D : Finset ℕ} {w v : ℕ → ℝ} (h : Close (scope N P (j+1)) E A D w v) :
    Close (scope N P j) E A D (fun n => avg N P n * w n) (fun n => avg N P n * v n) := by
  intro q _ χ hq
  have hi (p : ℕ) (hh : p ∈ P) :
      ‖weighted χ A (fun n => hit N p n * w n) -
       weighted χ D (fun n => hit N p n * v n)‖ ≤ E := by
    obtain ⟨h₁,h₂,_⟩ := hP p hh
    have : NeZero p := ⟨Nat.ne_of_gt h₁⟩
    exact LocalWeight.single h₂ χ (extend hq hh) h
  rw [formula,formula,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,
    div_le_iff₀ (by exact_mod_cast hp : (0:ℝ)<P.card)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hi).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem combine {U : ℕ → Prop} {E H : ℝ} (he : 0 ≤ E) (hh : 1 ≤ H) {A D : Finset ℕ}
    {u w v : ℕ → ℝ}
    (h₁ : Close U (H*E) A D (fun n => u n*w n) (fun n => u n*v n))
    (h₂ : Close U (H*(H*E)) A D (fun n => u n*(u n*w n)) (fun n => u n*(u n*v n))) :
    Close U (8*H^2*E) A D (fun n => 4*u n*(1-u n)*w n) (fun n => 4*u n*(1-u n)*v n) := by
  intro q _ χ hq
  have h₃ (S : Finset ℕ) (f : ℕ → ℝ) :
      weighted χ S (fun n => 4*u n*(1-u n)*f n) =
        4*(weighted χ S (fun n => u n*f n) - weighted χ S (fun n => u n*(u n*f n))) := by
    unfold weighted
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [h₃,h₃,← mul_sub,sub_sub_sub_comm,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h₁ q χ hq) (h₂ q χ hq))) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg (zero_le_one.trans hh) he)]

theorem transfer {N : ℕ} {P : Finset ℕ} (hp : 0 < P.card)
    (hP : TwistStats.band N (L N) P)
    {A D : Finset ℕ} (t : ℕ) {j : ℕ} {E : ℝ} (he : 0 ≤ E)
    {w v : ℕ → ℝ} (h : Close (scope N P (j+2^t)) E A D w v) :
    Close (scope N P j) (cost t * E) A D
      (fun n => boost t (avg N P n)*w n) (fun n => boost t (avg N P n)*v n) := by
  induction t generalizing j E w v with
  | zero =>
    rw [pow_zero] at h
    rw [show cost 0 = 1 by norm_num [cost],one_mul]
    exact avg_step (B:=32*L N) hp
      (fun p hm => ⟨(hP p hm).1.pos,(hP p hm).2.1,(hP p hm).2.2.2⟩) h
  | succ t ih =>
    rw [pow_succ 2 t,mul_two,← add_assoc] at h
    have h₂ := ih he h
    have h₃ := ih (mul_nonneg (zero_le_one.trans (one_le t)) he) h₂
    have h₁ : Close (scope N P j) (cost t*E) A D
        (fun n => boost t (avg N P n)*w n) (fun n => boost t (avg N P n)*v n) := by
      intro q _ χ hq
      exact h₂ q χ (mono (Nat.le_add_right _ _) hq)
    rw [cost_succ]
    exact combine he (one_le t) h₁ h₃

end
end Focus
