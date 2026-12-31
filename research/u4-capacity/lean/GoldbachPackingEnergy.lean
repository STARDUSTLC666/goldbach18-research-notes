import GoldbachLongPacking

/-!
# A quadratic potential for selecting one option in each round
-/

namespace PackingEnergy
open Finset Real
open scoped Classical
noncomputable section

theorem choose_two (K : Finset ℕ) (hk : K.Nonempty) (x y : ℕ → ℝ) {a b : ℝ}
    (hx : ∀ i ∈ K, 0 ≤ x i) (hy : ∀ i ∈ K, 0 ≤ y i)
    (ha : ∑ i ∈ K, x i ≤ a) (hb : ∑ i ∈ K, y i ≤ b) :
    ∃ i ∈ K, K.card * x i ≤ 2 * a ∧ K.card * y i ≤ 2 * b := by
  have hp : (0:ℝ) < K.card := Nat.cast_pos.mpr (card_pos.mpr hk)
  have low (z : ℕ → ℝ) (c : ℝ) (hz : ∀ i ∈ K, 0 ≤ z i)
      (hc : ∑ i ∈ K, z i ≤ c) :
      2 * (K.filter fun i => 2*c < K.card * z i).card < K.card := by
    let B := K.filter fun i => 2*c < K.card * z i
    rcases B.eq_empty_or_nonempty with h|hne
    · change 2*B.card < _
      rw [h,card_empty]
      simpa using card_pos.mpr hk
    have h₁ : ∑ _i ∈ B, 2*c < ∑ i ∈ B, (K.card:ℝ)*z i :=
      sum_lt_sum_of_nonempty hne fun _ h => (mem_filter.mp h).2
    rw [sum_const,nsmul_eq_mul,← mul_sum] at h₁
    have h₂ := (sum_le_sum_of_subset_of_nonneg (show B ⊆ K from filter_subset _ _)
      (fun i h _ => hz i h)).trans hc
    have h₃ := h₁.trans_le (mul_le_mul_of_nonneg_left h₂ hp.le)
    have hc' : 0 < c := lt_of_le_of_ne ((sum_nonneg hz).trans hc) (by
      intro he
      rw [← he] at h₃
      simp at h₃)
    have h₄ : 2*(B.card:ℝ) < K.card := lt_of_mul_lt_mul_right
      (by linarith only [h₃] : 2*(B.card:ℝ)*c < K.card*c) hc'.le
    exact_mod_cast h₄
  by_contra! h
  have hu : K ⊆ (K.filter fun i => 2*a < K.card*x i) ∪ (K.filter fun i => 2*b < K.card*y i) := by
    intro i hi
    by_cases he : K.card*x i ≤ 2*a
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h _ hi he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,not_le.mp he⟩)
  have h₁ := (card_le_card hu).trans (card_union_le _ _)
  have h₂ := low x a hx ha
  have h₃ := low y b hy hb
  omega

def energy (R : Finset ℕ) (u : ℕ → ℝ) := ∑ r ∈ R, (u r)^2
def pair (R : Finset ℕ) (u v : ℕ → ℝ) := ∑ r ∈ R, u r * v r

theorem step {R : Finset ℕ} {u v c w : ℕ → ℝ} {a b k : ℝ}
    (hk : 0 < k) (hc : ∀ r ∈ R, 0 ≤ c r)
    (hv : ∀ r ∈ R, 0 ≤ v r) (hw : ∀ r ∈ R, 0 ≤ w r)
    (h₁ : k * energy R u ≤ 4 * pair R u v + k*a)
    (h₂ : k * pair R u c ≤ 2 * pair R u w) (h₃ : energy R c ≤ b) :
    k * energy R (fun r => c r + u r) ≤
      4 * pair R (fun r => c r + u r) (fun r => w r + v r) + k * (b+a) := by
  have he : energy R (fun r => c r + u r) =
      energy R c + 2 * pair R u c + energy R u := by
    unfold energy pair
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun r _ => by ring)
  have hp : pair R u w + pair R u v ≤
      pair R (fun r => c r + u r) (fun r => w r + v r) := by
    unfold pair
    rw [← sum_add_distrib]
    exact sum_le_sum fun r hr => by
      linarith only [mul_nonneg (hc r hr) (add_nonneg (hw r hr) (hv r hr))]
  rw [he]
  linarith only [hp,h₁,h₂,mul_le_mul_of_nonneg_left h₃ hk.le]

theorem individual {R : Finset ℕ} {u v : ℕ → ℝ} {k p a t : ℝ}
    (hk : 0 < k) (hp : 0 ≤ p) (hu : ∀ r ∈ R, 0 ≤ u r)
    (hv : ∀ r ∈ R, v r ≤ k*p) (hs : ∑ r ∈ R, u r ≤ a)
    (he : k * energy R u ≤ 4 * pair R u v + k * t)
    {q : ℕ} (hq : q ∈ R) : (u q)^2 ≤ 4*p*a + t := by
  have h : pair R u v ≤ k*p*a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg hk.le hp))
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hv r hr) (hu r hr)
  have hi : (u q)^2 ≤ energy R u := single_le_sum (f:=fun r => (u r)^2)
    (fun _ _ => sq_nonneg _) hq
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_left hi hk.le,he,h]

end
end PackingEnergy
