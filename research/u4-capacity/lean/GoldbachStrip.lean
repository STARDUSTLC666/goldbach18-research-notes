import GoldbachNarrow
import GoldbachPsi

/-!
# A finite region of zeros and the U4 obstruction

The analytic implication is a hypothesis in this module.
GoldbachZero discharges it with the upstream signed explicit formula.
-/

namespace PsiWindow
open Finset Real Filter TwistLevels PairedBound PairedAsymptotic LoadAlternative
  SemiprimeReduction PsiBlock
open scoped Classical
noncomputable section

def Far (N a : ℕ) : Prop :=
  ∃ q : ℕ, ∃ _ : NeZero q, 3 ≤ q ∧ (q:ℝ) ≤ NarrowTest.bound N ∧
    ∃ χ : DirichletCharacter ℂ q, χ.IsPrimitive ∧ χ ≠ 1 ∧
      ∃ z : ℂ, χ.LFunction z = 0 ∧ 1/2 < z.re ∧ z.re < 1 ∧
        |z.im| ≤ √N / L N^a ∧ (a:ℝ) * ell N < (z.re-1/2) * L N

theorem height {x r : ℝ} (hx : 4 ≤ x) (hr : 1 ≤ r) (ht : r ≤ √x) :
    1 ≤ √x/r ∧ √x/r ≤ √x ∧ (√x/r)^2 ≤ x ∧ x/(√x/r) = √x*r := by
  have hp : 0 < r := by linarith
  have hy : 0 < √x := by linarith
  have hx' : 0 ≤ x := by linarith
  have hl : √x/r ≤ √x := div_le_self hy.le hr
  refine ⟨(one_le_div hp).mpr ht,hl,(pow_le_pow_left₀ (by positivity) hl 2).trans_eq
    (sq_sqrt hx'),?_⟩
  rw [div_div_eq_mul_div]
  apply (div_eq_iff hy.ne').mpr
  rw [mul_right_comm,← sq,sq_sqrt hx']

theorem strip_power {N a : ℕ} (hl : 1 ≤ L N) {x σ : ℝ} (hx : 1 ≤ x) (hu : x ≤ N)
    (hs : (σ-1/2)*L N ≤ (a:ℝ) * ell N) : x^σ ≤ √x*L N^a := by
  have hp : 0 < x := by linarith
  have hh : log x*(σ-1/2) ≤ (a:ℝ)*ell N := by
    rcases le_total σ (1/2) with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (log_nonneg hx) (sub_nonpos.mpr h)).trans
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg hl))
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (log_le_log hp hu) (sub_nonneg.mpr h)).trans hs
  rw [sqrt_eq_rpow,rpow_def_of_pos hp,rpow_def_of_pos hp,
    ← exp_log (pow_pos (by linarith : 0 < L N) a),← exp_add,exp_le_exp,Real.log_pow]
  unfold ell at hh
  linarith only [hh]

theorem logs {x T q : ℝ} (hx : 4 ≤ x) (hq : 1 ≤ q) (ht : 1 ≤ T) (hu : T ≤ √x) :
    log (q*(2*T+5)) * (1+log (T+1)) ≤ 4*(1+log (q*x))^2 := by
  have hp : 0 < q := by linarith
  have hb : 2*T+5 ≤ x^2 := by
    have hs : √x ≤ x := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    nlinarith only [hu,hs,hx,sq_nonneg (x-3)]
  have hy : 0 < x := by linarith
  have h₁ : log (2*T+5) ≤ 2*log x := by
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by linarith : 0 < 2*T+5) hb
  have h₂ : log (T+1) ≤ 2*log x :=
    (log_le_log (by linarith : 0 < T+1) (by linarith : T+1 ≤ 2*T+5)).trans h₁
  rw [log_mul hp.ne' (by linarith : 2*T+5 ≠ 0),log_mul hp.ne' hy.ne']
  have hn := log_nonneg hq
  have hm := log_nonneg (by linarith : 1 ≤ x)
  let b := 2*(1+(log q+log x))
  have hleft : log q+log (2*T+5) ≤ b := by unfold b; linarith
  have hright : 1+log (T+1) ≤ b := by unfold b; linarith
  have hh := mul_le_mul hleft hright (by linarith [log_nonneg (by linarith : 1 ≤ T+1)])
    (by unfold b; linarith)
  exact hh.trans_eq (by unfold b; ring)

def cost (C J : ℝ) := C + 4608*J + (log 4+4)

theorem cost_pos {C J : ℝ} (hc : 0 < C) (hj : 0 < J) : 0 < cost C J := by
  unfold cost
  have := Real.log_pos (by norm_num : (1:ℝ) < 4)
  positivity

theorem sum_bound {x T q r J : ℝ} (hx : 4 ≤ x) (hq : 1 ≤ q) (ht : 1 ≤ T) (hu : T ≤ √x)
    (hr : 1 ≤ r) (hj : 0 < J) (S : Finset ℂ) (m : ℂ → ℕ) (w : ℂ → ℂ)
    (hw : ∀ z ∈ S, ‖w z‖ ≤ 16*(x^z.re+x^(1-z.re))/(1+|z.im|))
    (hz : ∀ z ∈ S, x^z.re ≤ √x*r ∧ x^(1-z.re) ≤ √x*r)
    (hm : (∑ z ∈ S, (m z:ℝ)/(1+|z.im|)) ≤ 36*J*log (q*(2*T+5))*(1+log (T+1))) :
    ‖∑ z ∈ S, (m z:ℂ)*w z‖ ≤ 4608*J*r*√x*(1+log (q*x))^2 := by
  have hp : 0 < r := by linarith
  have hb : 0 < x := by linarith
  let A := 32*√x*r
  have ha : 0 < A := by unfold A; positivity
  have he (z : ℂ) (h : z ∈ S) : ‖(m z:ℂ)*w z‖ ≤ A*((m z:ℝ)/(1+|z.im|)) := by
    obtain ⟨h₁,h₂⟩ := hz z h
    have hl : ‖w z‖ ≤ A/(1+|z.im|) :=
      (hw z h).trans (div_le_div_of_nonneg_right (by unfold A; linarith only [h₁,h₂]) (by positivity))
    rw [norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hm ha.le).trans ?_
  have ht' := mul_le_mul_of_nonneg_left (logs hx hq ht hu) (show 0 ≤ A*(36*J) by positivity)
  unfold A at *
  linarith only [ht']

theorem small {C J x r q : ℝ} (hc : 0 < C) (hj : 0 < J) (hx : 4 ≤ x) (hq : 1 ≤ q)
    (hs : √x ≤ r) : (log 4+4)*x ≤ cost C J*r*√x*(1+log (q*x))^2 := by
  have hh : 0 ≤ log 4+4 := by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hr : 0 ≤ r := (sqrt_nonneg x).trans hs
  have hk : log 4+4 ≤ cost C J := by unfold cost; linarith
  have hm := one_le_mul_of_one_le_of_one_le hq (show 1 ≤ x by linarith)
  have hy : 1 ≤ (1+log (q*x))^2 := one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hm))
  apply le_trans _ (le_mul_of_one_le_right (by have := cost_pos hc hj; positivity) hy)
  rw [mul_assoc]
  have hl : x ≤ r*√x := by
    simpa only [← sq,Real.sq_sqrt (by linarith : 0 ≤ x)] using
      mul_le_mul_of_nonneg_right hs (sqrt_nonneg x)
  exact mul_le_mul hk hl (by linarith) (cost_pos hc hj).le

theorem combine {C J x r q : ℝ} (hr : 1 ≤ r)
    (hx : 4 ≤ x) {P Z : ℂ}
    (hf : ‖P+Z‖ ≤ C*(x/(√x/r))*(1+log (q*x))^2)
    (hz : ‖Z‖ ≤ 4608*J*r*√x*(1+log (q*x))^2) :
    ‖P‖ ≤ cost C J*r*√x*(1+log (q*x))^2 := by
  have hy : 0 < √x := sqrt_pos_of_pos (by linarith)
  have hp : 0 < r := by linarith
  have he : x/(√x/r) = √x*r := by
    rw [div_div_eq_mul_div]
    apply (div_eq_iff hy.ne').mpr
    rw [mul_right_comm,← sq,sq_sqrt (by linarith)]
  rw [he] at hf
  have hh := norm_sub_le (P+Z) Z
  rw [add_sub_cancel_right] at hh
  refine hh.trans ((add_le_add hf hz).trans ?_)
  have hv : 0 ≤ (log 4+4)*r*√x*(1+log (q*x))^2 := by
    have hh' : 0 ≤ log 4+4 := by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
    exact mul_nonneg (mul_nonneg (mul_nonneg hh' hp.le) hy.le) (sq_nonneg _)
  unfold cost
  linarith only [hv]

def Link : Prop := ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ¬ Far N a → NarrowTest.Control N (a+2)

theorem of_estimates {K : ℝ} (hk : 0 < K)
    (hs : ∀ N : ℕ, 2 ≤ L N → ∀ a : ℕ, ¬ Far N a →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ NarrowTest.bound N →
        χ ≠ 1 → Through N (K*L N^a) χ) : Link := by
  filter_upwards [grow.eventually (eventually_ge_atTop 2),variable_control hk] with N hl h
  intro a hz x hx hN q _ χ hq hχ
  exact h a q χ (hs N hl a hz q χ hq hχ) (hq.trans (min_le_left _ _)) x hx hN

theorem alternative_of (h : Link) (a : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ err N (2*a+19) →
      Far N a ∨ large N (2*a+20) B := by
  filter_upwards [h,NarrowTest.test_or_swap (a+2) B] with N hu hv
  rw [show 2*(a+2)+15 = 2*a+19 by omega,show 2*(a+2)+16 = 2*a+20 by omega] at hv
  intro hr
  rcases hv hr with hn|hs
  · exact Or.inl (by_contradiction fun hz => hn (hu a hz))
  exact Or.inr hs

theorem forced_of (h : Link) (hu : Published) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → ((representations N).card:ℝ) ≤ err N (2*a+19) → Far N a := by
  obtain ⟨B,_,hb⟩ := upper hu (2*a+20)
  filter_upwards [alternative_of h a B, hb] with N ha hn
  exact fun he hr => (ha hr).resolve_right (hn he)

theorem avoid_of (h : Link) (hu : Published) (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ Far N a → err N (2*a+19) < ((representations N).card:ℝ) := by
  filter_upwards [forced_of h hu a] with N hn
  exact fun he hz => lt_of_not_ge (fun hle => hz (hn he hle))

theorem refute_of (h : Link) (a : ℕ) (hf : ∃ᶠ N : ℕ in atTop,
    Even N ∧ ((representations N).card:ℝ) ≤ err N (2*a+19) ∧ ¬ Far N a) : ¬ Published := by
  intro hu
  obtain ⟨_,⟨he,hr,hz⟩,hw⟩ := (hf.and_eventually (forced_of h hu a)).exists
  exact hz (hw he hr)

def PrimitiveLine : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
    ∀ {z : ℂ}, χ.LFunction z = 0 → 0 < z.re → z.re < 1 → z.re = 1/2

theorem excludes (h : PrimitiveLine) (N a : ℕ) : ¬ Far N a := by
  rintro ⟨q,_,_,_,χ,hp,hχ,z,hz,hl,hu,_⟩
  exact hl.ne' (h χ hp hχ hz (by linarith) hu)

theorem abundance_of (h : Link) (hu : Published) (hg : PrimitiveLine) : PrimeInverse.Abundance := by
  intro j
  filter_upwards [avoid_of h hu j, grow.eventually (eventually_ge_atTop 1)] with N hh hl
  intro he
  exact lt_of_le_of_lt (LoadAlternative.mono_err (a:=j) hl (by omega : j ≤ 2*j+19))
    (hh he (excludes hg N j))

theorem goldbach_of (h : Link) (hu : Published) (hg : PrimitiveLine) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  filter_upwards [abundance_of h hu hg 0] with N hh
  intro he
  have hp : 0 < (representations N).card := by
    exact_mod_cast lt_of_le_of_lt (by positivity : (0:ℝ) ≤ √N * log N^0) (hh he)
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hm,hq⟩ := mem_filter.mp hp
  obtain ⟨ha,hp'⟩ := mem_filter.mp hm
  exact ⟨p,N-p,hp',hq,Nat.add_sub_of_le (mem_Ioo.mp ha).2.le⟩

end
end PsiWindow
