import GoldbachRootTransfer

/-!
# Joint residue and full small-prime profiles up to the complementary level
-/

namespace LongProfile
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProfileExpansion

def allowed (N q : ℕ) := (q:ℝ) * level N ≤ sqrt N

theorem payment {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      4 * sqrt (sqrt N) * tolerance C N * (level N:ℝ)^2 ≤ 2 * unitError N := by
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.logpower 1 (8*(C+6)),
    eventually_gt_atTop 1] with N h he hn
  change 8*(C+6)*log (log N)^1 ≤ log N at he
  rw [pow_one] at he
  have h₀ : (1:ℝ) < N := by exact_mod_cast hn
  have hl := zero_lt_one.trans_le h.2.1
  have hX : (1:ℝ) ≤ level N := by exact_mod_cast (positives h.2.2.1).1
  have hx : log (level N) ≤ log N / 16 :=
    (log_le_log (zero_lt_one.trans_le hX) (Nat.floor_le
      (Real.exp_pos (log N / 16)).le)).trans_eq (Real.log_exp _)
  have h4 : log 4 ≤ log (log N) := by
    have h₂ := h.2.2.1
    have hh : 4 ≤ log N := by nlinarith only [he,h₂,hc]
    exact log_le_log (by norm_num) hh
  have hg : 4 * sqrt (sqrt N) * (level N:ℝ)^2 ≤ lower (C+1) N := by
    have hy : 0 < lower (C+1) N := by unfold lower smoothScale; positivity
    rw [← log_le_log_iff (by positivity) hy,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_sqrt (sqrt_nonneg _),
      Real.log_sqrt (Nat.cast_nonneg _),Real.log_pow,CapacityUpper.log_lower h₀]
    norm_num
    linarith only [he,hx,h4]
  have ht : 0 ≤ tolerance C N := by unfold tolerance; positivity
  have hd : lower (C+1) N = lower C N / log N := by
    unfold lower smoothScale
    rw [Real.rpow_add hl,Real.rpow_one]
    ring
  rw [hd] at hg
  calc
    _ = 4 * sqrt (sqrt N) * (level N:ℝ)^2 * tolerance C N := by ring
    _ ≤ lower C N / log N * (tolerance C N + 1) := by
      exact mul_le_mul hg (by linarith) ht ((by positivity : 0 ≤
        4 * sqrt (sqrt N) * (level N:ℝ)^2).trans hg)
    _ = lower C N * (tolerance C N + 1) / log N := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right (price hc h.2.1 h₀.le).2 hl.le).trans_eq
      (by unfold unitError; field_simp)

theorem short {C : ℝ} {N q : ℕ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A)
    (hq : 1 ≤ q) (hQ : allowed N q) {f : ℕ × ℕ → ℝ} (hf : ∀ v, |f v| ≤ 1) :
    (∑ d ∈ D, approx N q f d) - (∑ a ∈ A, approx N q f a) ≤
      4 * sqrt (sqrt N) * tolerance C N * (level N:ℝ)^2 := by
  have hb : 0 ≤ tolerance C N := by unfold tolerance; positivity
  have h (m : ℕ) (hm : m ∈ Icc 1 (level N)) :
      (∑ d ∈ D, term N q f m d) - (∑ a ∈ A, term N q f m a) ≤
        4 * sqrt (sqrt N) * tolerance C N * level N := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    have h₃ : ((q*m:ℕ):ℝ) ≤ sqrt N := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) (Nat.cast_nonneg _)).trans hQ
    refine (le_abs_self _).trans ((RootTransfer.periodic hc hl hs ht (Nat.mul_pos hq h₁) h₃
      (periodic N q f m) (bounded hf N q m)).trans ?_)
    gcongr
  unfold approx
  rw [sum_comm,sum_comm (s:=A),← sum_sub_distrib]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  ring

theorem transfer {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → allowed N q → ∀ D A : Finset ℕ,
    Shape N D A → Tests C N D A → ∀ f : ℕ × ℕ → ℝ, (∀ v, |f v| ≤ 1) →
    (∑ d ∈ D, f (label N q d)) - (∑ a ∈ A, f (label N q a)) ≤ 266 * unitError N := by
  filter_upwards [ProfileSquares.asymptotics,ProfileTail.total,payment hc] with N hn hu hp
  intro q hq hl D A hs ht f hf
  have hd := (total_error (q:=q) hf (U:=D) (fun _ hm => (hs.1 _ hm).2)).trans hu
  have ha := (total_error (q:=q) hf (U:=A) (fun _ hm => (hs.2.1 _ hm).2.1)).trans hu
  have h₁ := (short hc hn.2.1 hs ht hq hl hf).trans hp
  have h₂ : 132 * (N:ℝ) / (Real.log N)^5 = 132 * unitError N := by unfold unitError; ring
  rw [h₂] at hd ha
  linarith only [(abs_le.mp hd).2,(abs_le.mp ha).1,h₁]

end
end LongProfile
