import GoldbachInverse

/-!
# From a uniform von Mangoldt character estimate to the block test for U4

This file imports Mathlib and the earlier local reductions only.
The estimate below is a hypothesis. Its conditional source is handled separately.
-/

namespace PsiBlock
open Finset Filter Real PrimeTest ResidueSwap TwistLevels
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

variable {q : ℕ}

def psi (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, χ (n : ZMod q) * (Λ n : ℂ)

def Estimate (K : ℝ) : Prop :=
  ∀ {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}, χ ≠ 1 →
    ∀ {x : ℝ}, 4 ≤ x → ‖psi x χ‖ ≤ K*√x*(1+log ((d:ℝ)*x))^2

def Through (N : ℕ) (K : ℝ) (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ {x : ℝ}, 4 ≤ x → x ≤ N → ‖psi x χ‖ ≤ K*√x*(1+log ((q:ℝ)*x))^2

theorem through [NeZero q] {K : ℝ} (h : Estimate K) (N : ℕ)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : Through N K χ := by
  intro x hx _
  exact h hχ hx

def atom (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then χ (n : ZMod q) * (log n : ℂ) else 0

def theta (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, atom χ n

theorem powers (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    ‖psi x χ - theta x χ‖ ≤ 2 * √x * log x := by
  have he : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext n; simp [Nat.succ_le_iff]
  unfold psi theta
  rw [he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((le_abs_self _).trans
    (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx)))
  unfold Chebyshev.psi Chebyshev.theta
  rw [sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro n _
  by_cases hp : n.Prime
  · simp [atom,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp only [atom,ite_eq_right hp,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

theorem abel {a b : ℕ} {B : ℝ} (f : ℕ → ℂ) (hab : a ≤ b)
    (hB : 0 ≤ B) (hp : ∀ k, a ≤ k → k ≤ b → ‖∑ n ∈ Ioc a k, f n‖ ≤ B)
    (w : ℕ → ℝ) (hw : Antitone w) (hn : 0 ≤ w b) :
    ‖∑ n ∈ Ioc a b, (w n:ℂ)*f n‖ ≤ w a*B := by
  induction b, hab using Nat.le_induction generalizing w with
  | base => simpa using mul_nonneg hn hB
  | succ b hb ih =>
    let u := fun k => w k - w (b+1)
    have hu : Antitone u := fun _ _ h => sub_le_sub_right (hw h) _
    have hx := ih (fun k ha hk => hp k ha (by omega)) u hu (sub_nonneg.mpr (hw (by omega)))
    have he : (∑ n ∈ Ioc a (b+1), (w n:ℂ)*f n) =
        (∑ n ∈ Ioc a b, (u n:ℂ)*f n) + (w (b+1):ℂ)*∑ n ∈ Ioc a (b+1), f n := by
      rw [sum_Ioc_succ_top hb,sum_Ioc_succ_top hb,mul_add,← add_assoc,mul_sum,← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      simp [u,sub_mul]
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add hx ?_).trans_eq
      (show u a*B + w (b+1)*B = w a*B by unfold u; ring))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (hp _ (by omega) le_rfl) hn

theorem interval_sum (χ : DirichletCharacter ℂ q) {x : ℝ}
    {k : ℕ} (hk : ⌊x⌋₊ ≤ k) :
    (∑ n ∈ Ioc ⌊x⌋₊ k, atom χ n) = theta k χ - theta x χ := by
  have he : Ioc 0 k = Ioc 0 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ k := by
    ext n
    simp only [mem_union,mem_Ioc]
    omega
  have hd : Disjoint (Ioc 0 ⌊x⌋₊) (Ioc ⌊x⌋₊ k) := by
    rw [disjoint_left]
    intro n hn hu
    exact (mem_Ioc.mp hu).1.not_ge (mem_Ioc.mp hn).2
  unfold theta
  rw [Nat.floor_natCast,he,sum_union hd,add_sub_cancel_left]

theorem unweight {x B : ℝ} (hx : 1 < x) (hB : 0 ≤ B) (χ : DirichletCharacter ℂ q)
    (hp : ∀ y : ℝ, x ≤ y → y ≤ 32*x → ‖theta y χ‖ ≤ B) :
    log x * ‖test χ (block x)‖ ≤ 2*B := by
  have hx' : 0 < x := by linarith
  have hlog := log_pos hx
  have hl : x ≤ 32*x := by linarith
  let w := fun n : ℕ => (log (max x (n:ℝ)))⁻¹
  have hw (n : ℕ) : 0 < log (max x (n:ℝ)) := log_pos (hx.trans_le (le_max_left _ _))
  have hm : Antitone w :=
    fun a b hab => inv_anti₀ (hw a) (Real.log_le_log (hx'.trans_le (le_max_left _ _))
      (max_le_max le_rfl (Nat.cast_le.mpr hab)))
  have hh (k : ℕ) (hk : ⌊x⌋₊ ≤ k) (hu : k ≤ ⌊32*x⌋₊) :
      ‖∑ n ∈ Ioc ⌊x⌋₊ k, atom χ n‖ ≤ 2*B := by
    rcases hk.eq_or_lt with rfl|ht
    · simp [hB]
    rw [interval_sum χ hk]
    have hk₁ := (Nat.floor_lt hx'.le).mp ht
    have hk₂ := (Nat.le_floor_iff (by positivity : 0 ≤ 32*x)).mp hu
    exact (norm_sub_le _ _).trans ((add_le_add (hp _ hk₁.le hk₂) (hp _ le_rfl hl)).trans_eq
      (two_mul B).symm)
  have ha := abel (atom χ) (Nat.floor_mono hl) (by positivity) hh w hm
    (inv_nonneg.mpr (hw _).le)
  have he : block x = (Ioc ⌊x⌋₊ ⌊32*x⌋₊).filter Nat.Prime := by
    ext n
    rw [PrimeTest.mem hx.le,mem_filter,mem_Ioc,Nat.floor_lt hx'.le,
      Nat.le_floor_iff (by positivity : 0 ≤ 32*x),and_assoc]
  have ht : test χ (block x) = ∑ n ∈ Ioc ⌊x⌋₊ ⌊32*x⌋₊, (w n:ℂ)*atom χ n := by
    unfold test
    rw [he,sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hn' := (Nat.floor_lt hx'.le).mp (mem_Ioc.mp hn).1
    by_cases pr : n.Prime
    · have hne : (log (n:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (hx.trans hn')).ne'
      simp only [atom,w,ite_eq_left pr,max_eq_right hn'.le,Complex.ofReal_inv]
      field_simp
    simp [atom,pr]
  have h0 : w ⌊x⌋₊ = (log x)⁻¹ := by simp [w,max_eq_left (Nat.floor_le hx'.le)]
  rw [ht]
  rw [h0,← div_eq_inv_mul] at ha
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hlog).mp ha)

theorem local_bound [NeZero q] {χ : DirichletCharacter ℂ q}
    {K : ℝ} (hK : 0 < K) {N : ℕ} (h : Through N K χ) (hl : 1 ≤ L N) (hq : (q:ℝ) ≤ N)
    {x y : ℝ} (hx : 4 ≤ x) (hi : x ≤ y) (hu : y ≤ 32*x) (hN : 32*x ≤ N) :
    ‖theta y χ‖ ≤ (54*K+12)*√x*(L N)^2 := by
  have hx' : 0 < x := by linarith
  have hy : 1 ≤ y := by linarith
  have hy' : 0 < y := by linarith
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hL : 0 < L N := by linarith
  have hr : √y ≤ 6*√x := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hx'.le]
    exact ⟨by positivity,by linarith⟩
  have h₁ : log y ≤ L N := log_le_log hy' (hu.trans hN)
  have h₂ : log q ≤ L N := log_le_log hq₀ hq
  have hw : 1+log ((q:ℝ)*y) ≤ 3*L N := by rw [log_mul hq₀.ne' hy'.ne']; linarith only [hl,h₁,h₂]
  have hp : 0 ≤ 1+log ((q:ℝ)*y) := by
    linarith only [log_nonneg (one_le_mul_of_one_le_of_one_le hq' hy)]
  have ht : ‖psi y χ‖ ≤ K*(6*√x)*(3*L N)^2 :=
    (h (hx.trans hi) (hu.trans hN)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hr hK.le)
      (pow_le_pow_left₀ hp hw 2) (sq_nonneg _) (by positivity))
  have he : ‖psi y χ - theta y χ‖ ≤ 2*(6*√x)*(L N)^2 :=
    (powers χ hy).trans (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
      (h₁.trans (by nlinarith : L N ≤ L N^2)) (log_nonneg hy) (by positivity))
  have hb := norm_sub_le (psi y χ) (psi y χ - theta y χ)
  rw [sub_sub_cancel] at hb
  exact hb.trans ((add_le_add ht he).trans_eq (by ring))

theorem sharp [NeZero q] {χ : DirichletCharacter ℂ q}
    {K : ℝ} (hK : 0 < K) {N : ℕ} (h : Through N K χ) (hl : 2 ≤ L N) (hq : (q:ℝ) ≤ N)
    {x : ℝ} (hx : 1 ≤ x) (hN : 32*x ≤ N) :
    ell N * ‖test χ (block x)‖ ≤ (54*K+32)*√x*(L N)^2 := by
  have hx' : 0 < x := by linarith
  have hL : 0 < L N := by linarith
  have he : 0 ≤ ell N := log_nonneg (by linarith : 1 ≤ L N)
  by_cases hs : x ≤ L N^2
  · have hb : ‖test χ (block x)‖ ≤ 32*x :=
      (PaddingWitness.trivial_bound _ _).trans (short hx)
    have hr : √x ≤ L N := Real.sqrt_le_iff.mpr ⟨hL.le,hs⟩
    have he' : ell N ≤ L N := (log_le_sub_one_of_pos hL).trans (by linarith)
    calc
      _ ≤ L N * (32*x) := mul_le_mul he' hb (norm_nonneg _) hL.le
      _ = 32 * √x * (L N * √x) := by
        rw [show 32 * √x * (L N * √x) = 32*L N*(√x)^2 by ring, sq_sqrt hx'.le]
        ring
      _ ≤ (54*K+32)*√x*(L N)^2 := by
        rw [sq]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hr hL.le) (by positivity) (by positivity)
  have hx₄ : 4 ≤ x := by nlinarith only [hl,hs]
  have hd : 2*ell N ≤ log x := by
    have ht := log_le_log (pow_pos hL 2) (le_of_not_ge hs)
    rw [log_pow] at ht
    norm_num at ht
    exact ht
  have hh := unweight (by linarith : 1 < x)
    (by positivity : 0 ≤ (54*K+12)*√x*(L N)^2) χ
    (fun _ hi hu => local_bound hK h (by linarith) hq hx₄ hi hu hN)
  have hu := (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans hh
  have hc : (54*K+12)*√x*(L N)^2 ≤ (54*K+32)*√x*(L N)^2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))
      (sq_nonneg _)
  linarith only [hu,hc]

theorem uniform {K : ℝ} (hK : 0 < K) (h : Estimate K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, 1 ≤ x → 32*x ≤ N →
      ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), (d:ℝ) ≤ N → χ ≠ 1 →
      ‖test χ (block x)‖ ≤ ε*√x*(L N)^2 := by
  filter_upwards [grow.eventually (eventually_ge_atTop 2),
    grow₂.eventually (eventually_ge_atTop ((54*K+32)/ε))] with N hl he
  intro x hx hN d _ χ hq hχ
  have ht : 54*K+32 ≤ ell N*ε := (div_le_iff₀ hε).mp he
  have he' : 0 < ell N := log_pos (by linarith : 1 < L N)
  apply le_of_mul_le_mul_left _ he'
  refine (sharp hK (through h N hχ) hl hq hx hN).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _)) (sq_nonneg _)

theorem control {K : ℝ} (hK : 0 < K) (h : Estimate K) :
    ∀ᶠ N : ℕ in atTop, Control N 2 := by
  filter_upwards [uniform hK h zero_lt_one] with N hh
  intro x hx hN d _ χ hq hχ
  simpa only [one_mul] using hh x hx hN d χ hq hχ

theorem cancellation {K : ℝ} (hK : 0 < K) (h : Estimate K) : PrimeInverse.Cancellation :=
  ⟨2,control hK h⟩

theorem finite_test [NeZero q] {χ : DirichletCharacter ℂ q}
    {K : ℝ} (hK : 0 < K) {N : ℕ} (hl : 2 ≤ L N)
    (he : 54*K+32 ≤ ell N) (a : ℕ) (h : Through N (K * L N^a) χ)
    (hq : (q:ℝ) ≤ N) {x : ℝ} (hx : 1 ≤ x) (hN : 32*x ≤ N) :
    ‖test χ (block x)‖ ≤ √x * L N^(a+2) := by
  have hL : 0 < L N := by linarith
  have hel : 0 < ell N := log_pos (by linarith : 1 < L N)
  have hj : 1 ≤ L N^a := one_le_pow₀ (by linarith)
  have hh : 54*(K*L N^a)+32 ≤ ell N * L N^a := by
    linarith only [hj,mul_le_mul_of_nonneg_right he (show 0 ≤ L N^a by positivity)]
  apply le_of_mul_le_mul_left _ hel
  refine (sharp (by positivity : 0 < K*L N^a) h hl hq hx hN).trans ?_
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sqrt_nonneg x))
    (sq_nonneg (L N))).trans_eq (by ring)

theorem variable_control {K : ℝ} (hK : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∀ (a d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d),
      Through N (K * L N^a) χ → (d:ℝ) ≤ N →
      ∀ x : ℝ, 1 ≤ x → 32*x ≤ N → ‖test χ (block x)‖ ≤ √x * L N^(a+2) := by
  filter_upwards [grow.eventually (eventually_ge_atTop 2),
    grow₂.eventually (eventually_ge_atTop (54*K+32))] with N hl he
  intro a d _ χ h hq x hx hN
  exact finite_test hK hl he a h hq hx hN

end
end PsiBlock
