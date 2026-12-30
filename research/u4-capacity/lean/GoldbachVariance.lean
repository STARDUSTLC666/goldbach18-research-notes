import GoldbachNearOne

/-!
# Simultaneous rounding with the total weight in the exponential potential
-/

namespace MassRound
open Finset Real TwistLevels RoundTests ResidueSwap
open scoped Classical
noncomputable section

theorem one_step {w v t : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (hv : |v| ≤ 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-w)*exp (t*(-w)*v) + w*exp (t*(1-w)*v) ≤ exp (w*t^2) := by
  have h (a : ℝ) (ha : |a| ≤ 1) :
      exp (t*a*v) ≤ 1+t*a*v+t^2*a^2 := by
    have hx : |t*a*v| ≤ t := by
      rw [abs_mul,abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_right (mul_nonneg ht.1 (abs_nonneg _)) hv).trans
        (mul_le_of_le_one_right ht.1 ha)
    have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans ht.2))).2
    have hh' := mul_le_of_le_one_right (sq_nonneg (t*a)) (by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hv : v^2 ≤ 1)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (h (-w) (by rw [abs_neg,abs_of_nonneg hw.1]; exact hw.2))
    (sub_nonneg.mpr hw.2)
  have h₂ := mul_le_mul_of_nonneg_left (h (1-w) (by
    rw [abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact sub_le_self _ hw.1)) hw.1
  linarith only [h₁,h₂,add_one_le_exp (w*t^2),sq_nonneg (w*t)]

def pot (I : Finset (ℕ → ℝ)) (b : (ℕ → ℝ) → ℝ) := ∑ v ∈ I, exp (b v)

theorem choose (I : Finset (ℕ → ℝ)) (hi : ∀ v ∈ I, ∀ x, |v x| ≤ 1)
    {w t : ℝ} (hw : w ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (b : (ℕ → ℝ) → ℝ) (x : ℕ) :
    pot I (fun v => b v + t*(-w)*v x) ≤ pot I b * exp (w*t^2) ∨
    pot I (fun v => b v + t*(1-w)*v x) ≤ pot I b * exp (w*t^2) := by
  have h : (1-w)*pot I (fun v => b v + t*(-w)*v x) +
      w*pot I (fun v => b v + t*(1-w)*v x) ≤ pot I b * exp (w*t^2) := by
    unfold pot
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_mul]
    refine sum_le_sum fun v hv => ?_
    rw [exp_add,exp_add]
    linarith only [mul_le_mul_of_nonneg_left (one_step hw (hi v hv x) ht) (exp_pos (b v)).le]
  by_contra! hn
  rcases eq_or_lt_of_le hw.2 with he|hl
  · subst w
    exact (not_le.mpr hn.2) (by simpa using h)
  · linarith only [h,mul_lt_mul_of_pos_left hn.1 (sub_pos.mpr hl),
      mul_le_mul_of_nonneg_left hn.2.le hw.1]

theorem select (I : Finset (ℕ → ℝ)) (hi : ∀ v ∈ I, ∀ x, |v x| ≤ 1)
    (w : ℕ → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0:ℝ) 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (S : Finset ℕ) :
    ∃ V ⊆ S, pot I (fun v => t*((∑ x ∈ V, v x) - ∑ x ∈ S, w x*v x)) ≤
      (I.card:ℝ)*exp (mass S w*t^2) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [pot,mass]⟩
  | @insert x S hx ih =>
    obtain ⟨V,hV,h⟩ := ih
    let b := fun v : ℕ → ℝ => t*((∑ i ∈ V, v i) - ∑ i ∈ S, w i*v i)
    have hb : pot I b * exp (w x*t^2) ≤ (I.card:ℝ)*exp (mass (insert x S) w*t^2) := by
      rw [mass,sum_insert hx,add_comm (w x),add_mul,exp_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le
    rcases choose I hi (hw x) ht b x with h₁|h₂
    · refine ⟨V,hV.trans (subset_insert _ _),le_trans (le_of_eq ?_) (h₁.trans hb)⟩
      apply congrArg (pot I)
      funext v
      rw [sum_insert hx]
      unfold b
      ring
    · refine ⟨insert x V,insert_subset_insert x hV,le_trans (le_of_eq ?_) (h₂.trans hb)⟩
      apply congrArg (pot I)
      funext v
      rw [sum_insert (fun hh => hx (hV hh)),sum_insert hx]
      unfold b
      ring

theorem pick {N : ℕ} {x : ℝ} (hN : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (hx : L N ≤ √x) (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n, w n ∈ Set.Icc (0:ℝ) 1)
    (hs : mass S w * L N ≤ 256*x) :
    ∃ V ⊆ S, |(V.card:ℝ) - mass S w| ≤ 520 * √x ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), q ≤ N →
        ‖test χ V - weighted χ S w‖ ≤ 520 * √x := by
  have hp : 0 < L N := by linarith
  have hr : 0 < √x := by linarith
  have hx' := sqrt_pos.mp hr
  let t := L N / √x
  have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hp.le hr.le,(div_le_one hr).mpr hx⟩
  obtain ⟨V,hV,hp'⟩ := select (rows N) (rows_bounded _) w hw ht S
  have he : mass S w * t^2 ≤ 256 * L N := by
    unfold t
    rw [div_pow,sq_sqrt hx'.le,← mul_div_assoc,div_le_iff₀ hx']
    linarith only [mul_le_mul_of_nonneg_right hs hp.le]
  have h8 : (8:ℝ) ≤ exp 3 := by
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have he' := pow_le_pow_left₀ (by norm_num) h₂ 3
    rw [show (3:ℝ) = 1+1+1 by norm_num, exp_add,exp_add]
    linarith only [he']
  have hcard : ((rows N).card:ℝ) * exp (mass S w*t^2) ≤ exp (260 * L N) := by
    refine (mul_le_mul ((size hN).trans (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)))
      (Real.exp_le_exp.mpr he) (exp_pos _).le (by positivity)).trans ?_
    have hn : (N:ℝ)^2 = exp (L N + L N) := by
      rw [L,exp_add,exp_log (by linarith : (0:ℝ) < N),sq]
    rw [hn,← exp_add,← exp_add,Real.exp_le_exp]
    linarith
  have h (v : ℕ → ℝ) (hv : v ∈ rows N) :
      (∑ i ∈ V, v i) - ∑ i ∈ S, w i*v i ≤ 260*√x := by
    have hh := exp_le_exp.mp ((single_le_sum (fun u _ => (exp_pos _).le) hv).trans (hp'.trans hcard))
    unfold t at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ hr] at hh
    apply le_of_mul_le_mul_left _ hp
    linarith only [hh]
  have key (f : ℕ → ℂ) (hf : f ∈ family N) :
      ‖(∑ x ∈ V, f x) - ∑ x ∈ S, (w x:ℂ)*f x‖ ≤ 520 * √x := by
    have hh (v : ℕ → ℝ) (hv : v ∈ signs f) := h v (mem_biUnion.mpr ⟨f,hf,hv⟩)
    have h₁ := hh (fun x => (f x).re) (by simp [signs])
    have h₂ := hh (fun x => -(f x).re) (by simp [signs])
    have h₃ := hh (fun x => (f x).im) (by simp [signs])
    have h₄ := hh (fun x => -(f x).im) (by simp [signs])
    simp only [mul_neg,sum_neg_distrib] at h₂ h₄
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_sum,Complex.im_sum,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    refine (add_le_add (abs_le.mpr ⟨?_,h₁⟩) (abs_le.mpr ⟨?_,h₃⟩)).trans (by linarith)
    · linarith only [h₂]
    · linarith only [h₄]
  refine ⟨V,hV,?_,fun q _ χ hq => key _ (contains hq χ)⟩
  have hv := key (fun _ => 1) (mem_insert_self _ _)
  simp only [sum_const,nsmul_eq_mul,mul_one,← Complex.ofReal_sum] at hv
  rw [← Real.norm_eq_abs,← Complex.norm_real, Complex.ofReal_sub,Complex.ofReal_natCast]
  exact hv

end
end MassRound
