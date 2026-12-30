import GoldbachTail

/-!
# A uniform sum of the absolute contributions in the explicit formula
-/

namespace SmoothWindow
open Finset Filter Real GoldbachR581 TwistLevels
open LixiangAnalyticNumberTheory.DirichletLFunctions
  LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ContDiff
open scoped Classical
noncomputable section

def series (n : ℕ) : ℝ := 1/((n:ℝ)+1)^2

theorem finite : Summable series := by
  have h := (summable_nat_add_iff (f:=fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  unfold series
  simpa only [Nat.cast_add,Nat.cast_one] using h

variable {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}

theorem panel {N : ℕ} (hl : 1 ≤ L N) (hd : (d:ℝ) ≤ N) (hχ : χ ≠ 1)
    {W : ℂ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (hw : ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 →
       ∀ n : ℕ, (n:ℝ) ≤ |z.im| → ‖W z‖ ≤ B / ((n:ℝ)+1)^4) :
    ‖∑' z, dirichletCriticalZeroTerm χ W z‖ ≤
      45*jensenUnitZeroDensityConst*L N*B*(∑' n, series n) := by
  let F := fun z => ‖dirichletCriticalZeroTerm χ W z‖
  let i (z : ℂ) := ⌊|z.im|⌋₊
  let R := 45*jensenUnitZeroDensityConst*L N
  have hj := jensenUnitZeroDensityConst_pos
  have hp : 0 < L N := by linarith
  have hr : 0 ≤ R := by unfold R; positivity
  let b := fun n => R*B*series n
  have hh : Summable b := finite.mul_left _
  have bound (S : Finset ℂ) : ∑ z ∈ S, F z ≤ ∑' n, b n := by
    let T := S.filter fun z => F z ≠ 0
    have hT : ∑ z ∈ T, F z = ∑ z ∈ S, F z :=
      sum_subset (filter_subset _ _) fun z hz h => by_contra fun hf => h (mem_filter.mpr ⟨hz,hf⟩)
    rw [← hT,← sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem i hz) F]
    refine (sum_le_sum (g:=b) ?_).trans (hh.sum_le_tsum _ (fun n _ => by unfold b series; positivity))
    intro n _
    let Q := T.filter (fun z => i z = n)
    have ha (z : ℂ) (hz : z ∈ Q) := active (χ:=χ) (W:=W) (mem_filter.mp (mem_filter.mp hz).1).2
    have hs : Q ⊆ characterStripZeros χ (n+1) := by
      intro z hz
      obtain ⟨h₁,h₂,h₃,_⟩ := ha z hz
      have ht : |z.im| ≤ (n:ℝ)+1 := by
        have he : ⌊|z.im|⌋₊ = n := (mem_filter.mp hz).2
        rw [← he]
        exact (Nat.lt_floor_add_one _).le
      exact (mem_characterStripZeros _).mpr ⟨h₁,h₂,(abs_le.mp ht).1,(abs_le.mp ht).2,h₃⟩
    have hq : ∑ z ∈ Q, (characterZeroMultiplicity χ z:ℝ) ≤ R*((n:ℝ)+1)^2 :=
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)).trans (slab hl hd hχ n)
    calc
      _ ≤ ∑ z ∈ Q, (characterZeroMultiplicity χ z:ℝ)*(B/((n:ℝ)+1)^4) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨h₁,h₂,h₃,h₄⟩ := ha z hz
        have he : ⌊|z.im|⌋₊ = n := (mem_filter.mp hz).2
        have ht : (n:ℝ) ≤ |z.im| := he ▸ Nat.floor_le (abs_nonneg z.im)
        exact h₄.le.trans (mul_le_mul_of_nonneg_left (hw z h₁ h₂ h₃ n ht) (Nat.cast_nonneg _))
      _ ≤ R*((n:ℝ)+1)^2*(B/((n:ℝ)+1)^4) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right hq (by positivity)
      _ = b n := by unfold b series; field_simp
  have hs : Summable F := summable_of_sum_le (fun _ => norm_nonneg _) bound
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_of_sum_le bound).trans_eq
    (show (∑' n, b n) = R*B*(∑' n, series n) by unfold b; rw [tsum_mul_left]))

theorem negligible : ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q) {x : ℝ},
    2 ≤ x → ‖∑' n, laplaceTransform (shift x) (dirichletTrivialZero ψ n)‖ ≤ C := by
  obtain ⟨B,hb,h⟩ := decay 1
  refine ⟨2*B,by positivity,?_⟩
  intro q ψ x hx
  have hx' : 0 < x := by linarith
  have hh (n : ℕ) :
      ‖laplaceTransform (shift x) (dirichletTrivialZero ψ n)‖ ≤ (1/2:ℝ)^n * B := by
    have h₁ : (dirichletTrivialZero ψ n).re ≤ -(n:ℝ) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp <;> linarith
    have h₂ := h _ (show (dirichletTrivialZero ψ n).re ≤ 1 by linarith)
    rw [transform]
    refine mul_le_mul ?_ ((le_mul_of_one_le_left (norm_nonneg _)
      (le_add_of_nonneg_right (by positivity))).trans h₂) (norm_nonneg _) (by positivity)
    have he : (dirichletTrivialZero ψ n).re * log x ≤ -(n:ℝ)*log 2 :=
      (mul_le_mul_of_nonneg_right h₁ (log_nonneg (by linarith))).trans
        (mul_le_mul_of_nonpos_left (log_le_log (by norm_num) hx) (by simp))
    refine (exp_le_exp.mpr he).trans_eq ?_
    rw [neg_mul,exp_neg,exp_nat_mul,exp_log (by norm_num),one_div,inv_pow]
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right B
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hg
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hh hg).trans_eq ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem primitive (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ}, 1 ≤ L N → ∀ {U : ℕ → Prop}, ¬ Far N k U →
      ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q), 3 ≤ q → U q → (q:ℝ) ≤ N →
      ψ.IsPrimitive → ψ ≠ 1 → ∀ {x : ℝ}, 2 ≤ x → x ≤ N →
      ‖mangoldtSum ψ (shift x)‖ ≤ K*√x*L N := by
  obtain ⟨B,hb,he⟩ := envelope k
  obtain ⟨C,hc,ht⟩ := negligible
  have hj := jensenUnitZeroDensityConst_pos
  have hS : 0 ≤ ∑' n, series n := tsum_nonneg fun n => by unfold series; positivity
  refine ⟨C+45*jensenUnitZeroDensityConst*B*(∑' n, series n),by positivity,?_⟩
  intro N hl U hf q _ ψ hq hu hd hp hψ x hx hn
  have hs : 1 ≤ x := by linarith
  have h := panel hl hd hψ (W:=laplaceTransform (shift x)) (mul_nonneg hb.le (sqrt_nonneg x))
    (fun z _ hz hh => he hs hn z hz fun hi => le_of_not_gt fun h' =>
      hf ⟨q,inferInstance,hq,hu,ψ,hp,hψ,z,hh,h',hz,hi⟩)
  rw [mangoldtSum_eq_full_zero_sums hp (translated x) (interval x) (log_pos (by linarith)),
    ite_eq_right (by omega : q ≠ 1),zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have hc' := (ht ψ hx).trans (le_mul_of_one_le_right hc.le
    (one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hs) hl))
  linarith only [hc',h]

end
end SmoothWindow
