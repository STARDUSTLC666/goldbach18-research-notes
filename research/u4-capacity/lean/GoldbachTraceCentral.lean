import GoldbachTraceScale

/-!
# Recover ordered prime pairs from the weighted sum on units
-/

namespace TraceCentral
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open TraceReflection TraceMangoldt

def central (N : ℕ) := (representations N).filter fun p : ℕ =>
  √N ≤ (p:ℝ) ∧ √N ≤ ((N-p:ℕ):ℝ) ∧ p ≠ N-p

theorem ends (N : ℕ) : ((representations N).card:ℝ) ≤ (central N).card + 2*√N + 1 := by
  let E := Icc 1 ⌊√N⌋₊
  have he : E.card = ⌊√N⌋₊ := by simp [E,Nat.card_Icc]
  have hi : representations N ⊆ (central N ∪ E) ∪ E.image (fun p => N-p) ∪ {N/2} := by
    intro p hp
    obtain ⟨hm,hq⟩ := mem_filter.mp hp
    have h₁ := mem_Ioo.mp (mem_filter.mp hm).1
    have h₂ := Nat.Prime.pos hq
    by_cases h : p = N-p
    · exact mem_union_right _ (mem_singleton.mpr (by omega))
    apply mem_union_left
    by_cases hx : √N ≤ (p:ℝ)
    · by_cases hy : √N ≤ ((N-p:ℕ):ℝ)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hx,hy,h⟩))
      exact mem_union_right _ (mem_image.mpr ⟨N-p,mem_Icc.mpr
        ⟨h₂,Nat.le_floor (le_of_not_ge hy)⟩,by omega⟩)
    exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega,Nat.le_floor (le_of_not_ge hx)⟩))
  have ht := (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le))
      le_rfl))
  rw [he,card_singleton] at ht
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at hh
  linarith only [hh,Nat.floor_le (Real.sqrt_nonneg N)]

theorem weighted (N : ℕ) (hn : 0 < N) :
    (central N).card * (log N)^2 ≤ 4 * joint N := by
  have hi : central N ⊆ points N := by
    intro p hp
    obtain ⟨hm,_,_,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hq⟩ := mem_filter.mp hm
    obtain ⟨ha,hp'⟩ := mem_filter.mp hx
    have ht := mem_Ioo.mp ha
    have hc := (Nat.coprime_primes hp' hq).mpr he
    have hw := (Nat.coprime_sub_self_right ht.2.le).mp hc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hw⟩
  have hl {p : ℕ} (hp : √N ≤ (p:ℝ)) : log N / 2 ≤ log p := by
    rw [← Real.log_sqrt (Nat.cast_nonneg _)]
    exact Real.log_le_log (by positivity) hp
  have hw (p : ℕ) (hp : p ∈ central N) : (log N)^2 ≤ 4 * (Λ p * Λ (N-p)) := by
    obtain ⟨hm,hp,hq,_⟩ := mem_filter.mp hp
    obtain ⟨hx,hq'⟩ := mem_filter.mp hm
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hx).2,
      ArithmeticFunction.vonMangoldt_apply_prime hq']
    have hh := Real.log_natCast_nonneg N
    linarith only [mul_le_mul (hl hp) (hl hq) (by positivity) (Real.log_natCast_nonneg p)]
  have hs := sum_le_sum hw
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hi
    (fun _ _ _ => by positivity)) (by norm_num))

theorem lower : ∀ᶠ N : ℕ in atTop,
    (representations N).card * (log N)^2 ≤ 4 * joint N + (N:ℝ)/log N := by
  filter_upwards [RareCut.slow 3 3,eventually_gt_atTop 1] with N h hn
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hh : 1 ≤ √N := Real.one_le_sqrt.mpr (by exact_mod_cast hn.le)
  have he : (2*√N+1)*(log N)^2 ≤ (N:ℝ)/log N := by
    rw [le_div_iff₀ hl]
    have hp := mul_le_mul_of_nonneg_right h (sqrt_nonneg N)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hp
    linarith only [hp,mul_le_mul_of_nonneg_right hh (pow_nonneg hl.le 3)]
  linarith only [he,weighted N (by omega),mul_le_mul_of_nonneg_right (ends N) (sq_nonneg (log N))]

end
end TraceCentral
