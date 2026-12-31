import GoldbachRootCost

/-!
# Distinct neighbors at almost every modulus of any prescribed nonempty subfamily
-/

namespace RootRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PackingMenu RootPacking ProfileRows PairedAsymptotic

def rowsAt (P : ℕ → Finset Edge) (q : ℕ) := (P q).image Prod.fst

def good (N : ℕ) (P : ℕ → Finset Edge) (I : Finset ℕ) (d : ℕ) :=
  log N * (missing I (rowsAt P) d).card ≤ (I.card:ℝ)

def thin (N : ℕ) (P : ℕ → Finset Edge) (I U : Finset ℕ) := U.filter (good N P I)

theorem loss {C : ℝ} {N : ℕ} {D A I : Finset ℕ} {P : ℕ → Finset Edge}
    (hp : packed C N D A P) (hi : I ⊆ RootLengths.moduli N) (hne : I.Nonempty) :
    ((D \ thin N P I D).card:ℝ) ≤ 671 * N / (log N)^3 := by
  have hq (q : ℕ) (hq : q ∈ I) :
      ((D \ rowsAt P q).card:ℝ) ≤ RootPacking.error N := by
    obtain ⟨hm,hb⟩ := hp.2 q (hi hq)
    have hs : rowsAt P q ⊆ D := image_subset_iff.mpr fun e he => (hm.2.2 e he).1
    have h : ((D \ rowsAt P q).card:ℝ) + (rowsAt P q).card = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hs
    rw [rowsAt,card_image_of_injOn hm.1] at h
    unfold rowsAt
    linarith only [h,hb]
  have hl (d : ℕ) (hd : d ∈ D \ thin N P I D) :
      (I.card:ℝ) ≤ log N * (missing I (rowsAt P) d).card := by
    obtain ⟨hd',hh⟩ := Finset.mem_sdiff.mp hd
    exact (lt_of_not_ge (fun h => hh (mem_filter.mpr ⟨hd',h⟩))).le
  have hu := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hu
  have h₂ : (∑ d ∈ D \ thin N P I D, ((missing I (rowsAt P) d).card:ℝ)) ≤
      ∑ d ∈ D, ((missing I (rowsAt P) d).card:ℝ) :=
    sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
  rw [count_missing D] at h₂
  have h₃ := h₂.trans (sum_le_sum hq)
  rw [sum_const,nsmul_eq_mul] at h₃
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr hne) : (0:ℝ) < I.card)
  refine (hu.trans (mul_le_mul_of_nonneg_left h₃ (Real.log_natCast_nonneg N))).trans_eq ?_
  unfold RootPacking.error unitError
  by_cases hz : log N = 0
  · simp [hz]
  field_simp

theorem partners {C : ℝ} {N d : ℕ} {D A I : Finset ℕ} {P : ℕ → Finset Edge}
    (hp : packed C N D A P) (hi : I ⊆ RootLengths.moduli N) (hg : good N P I d) :
    ∃ J ⊆ I, log N * ((I \ J).card:ℝ) ≤ I.card ∧ ∃ f : ℕ → ℕ,
      Set.InjOn f (J : Set ℕ) ∧ ∀ q ∈ J, (d,f q) ∈ P q := by
  let J := I.filter fun q => d ∈ rowsAt P q
  have hj : J ⊆ I := filter_subset _ _
  have h (q : ℕ) (hq : q ∈ J) : ∃ a, (d,a) ∈ P q := by
    obtain ⟨e,he,h₁⟩ := mem_image.mp (mem_filter.mp hq).2
    exact ⟨e.2,by rw [← h₁]; exact he⟩
  choose! f hf using h
  refine ⟨J,hj,?_,f,?_,hf⟩
  · rw [show I \ J = missing I (rowsAt P) d by ext; simp [J,missing]; tauto]
    exact hg
  · intro q hq r hr he
    by_contra hne
    have hd := hp.1 (hi (hj hq)) (hi (hj hr)) hne
    exact disjoint_left.mp hd (hf q hq) (by rw [he]; exact hf r hr)

theorem price {N : ℕ} (hl : 1 ≤ log N) (hll : 1 ≤ log (log N)) :
    RootPacking.error N ≤ 671 * N / (log N)^3 ∧
    671 * N / (log N)^3 ≤ 671 * scale N := by
  have hp := zero_lt_one.trans_le hl
  constructor
  · unfold RootPacking.error unitError
    field_simp
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  · rw [scale,← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hll)) (by positivity)

end
end RootRows
