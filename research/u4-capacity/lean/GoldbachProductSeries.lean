import GoldbachProductMean

/-!
# Periodic expansions with separate bounds for the number of terms and their periods
-/

namespace ProductSeries
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductMean PeriodAverage

def series (P B Q : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (I : Finset ι) (g : ι → ℕ → ℝ),
    I.card ≤ B ∧ (∀ n, f n = ∑ i ∈ I, g i n) ∧ ∀ i ∈ I,
    (∀ n, |g i n| ≤ 1) ∧ ∃ q, 0 < q ∧ q ≤ Q ∧ q ∣ P ∧ PeriodicAt q (g i)

theorem square {P B Q : ℕ} {f : ℕ → ℝ} (h : series P B Q f) :
    series P (B^2) (Q^2) (fun n => (f n)^2) := by
  obtain ⟨ι,I,g,hb,he,hu⟩ := h
  refine ⟨ι × ι,I ×ˢ I,fun i n => g i.1 n * g i.2 n,?_,?_,?_⟩
  · rw [card_product,sq]
    exact Nat.mul_le_mul hb hb
  · intro n
    dsimp only
    rw [sq,he,sum_product,sum_mul]
    simp_rw [mul_sum]
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨ha,a,ha',ha₁,ha₂,ha₃⟩ := hu i hi
  obtain ⟨hb,b,hb',hb₁,hb₂,hb₃⟩ := hu j hj
  refine ⟨fun n => ?_,a.lcm b,Nat.lcm_pos ha' hb',?_,Nat.lcm_dvd ha₂ hb₂,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (ha _)
  · rw [sq]
    exact (Nat.lcm_le_mul ha' hb').trans (Nat.mul_le_mul ha₁ hb₁)
  exact fun _ _ e => congrArg₂ (· * ·) (ha₃ _ _ (e.of_dvd (Nat.dvd_lcm_left _ _)))
    (hb₃ _ _ (e.of_dvd (Nat.dvd_lcm_right _ _)))

theorem on_row {P B Q m : ℕ} {f : ℕ → ℝ} (h : series P B Q f)
    (hm : 0 < m) (r : ℕ) :
    series (m*P) B (m*Q) (fun n => if n % m = r then f n else 0) := by
  obtain ⟨ι,I,g,hb,he,hu⟩ := h
  refine ⟨ι,I,fun i n => if n % m = r then g i n else 0,hb,?_,?_⟩
  · intro n
    by_cases e : n % m = r <;> simp [e,he]
  intro i hi
  obtain ⟨h₁,q,hq,h₂,h₃,h₄⟩ := hu i hi
  refine ⟨fun n => ?_,m*q,Nat.mul_pos hm hq,Nat.mul_le_mul_left _ h₂,
    Nat.mul_dvd_mul_left _ h₃,?_⟩
  · dsimp only
    split
    · exact h₁ _
    norm_num
  intro a b e
  have ee : a % m = b % m := e.of_dvd (dvd_mul_right _ _)
  dsimp only
  rw [ee,h₄ a b (e.of_dvd (dvd_mul_left _ _))]

theorem interval {P B Q : ℕ} {f : ℕ → ℝ} (h : series P B Q f)
    (hp : 0 < P) (R : ℕ) {p : ℕ} (hc : ∀ q : ℕ, 0 < q → q ≤ Q → p.Coprime q) :
    ∑ n ∈ range R, f (p*n) ≤ R * mean P f + (B:ℝ)*Q := by
  obtain ⟨ι,I,g,hb,he,hu⟩ := h
  have hi (i : ι) (hi : i ∈ I) :
      ∑ n ∈ range R, g i (p*n) ≤ R * mean P (g i) + Q := by
    obtain ⟨h₀,q,hq,h₁,h₂,h₃⟩ := hu i hi
    have hh := mean_bound hq (g:=fun n => g i (p*n))
      (fun _ _ e => h₃ _ _ (e.mul_left _)) (fun _ => h₀ _) R
    rw [mean_mul hq (hc q hq h₁) h₃,mul_one,← lift hp hq h₂ h₃] at hh
    exact hh.trans (add_le_add le_rfl (Nat.cast_le.mpr h₁))
  rw [show f = fun n => ∑ i ∈ I, g i n from funext he,sum_comm,average_sum]
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (Nat.cast_nonneg _))

end
end ProductSeries
