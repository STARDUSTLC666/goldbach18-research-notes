import GoldbachFreeRows

/-!
# A single fourth-moment payment for all rows of a table
-/

namespace FreeTail
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeTarget MarkedUniform PairedAsymptotic FreeTransfer

theorem small {N z m : ℕ} (hn : 1 ≤ N) (hz : 1 ≤ z) (hz' : z^2 ≤ level N)
    (hm : m ≤ level N ^ 3) : z^4*m ≤ N := by
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (one_le_pow₀ hz).trans hz'
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ := (pow_le_pow_right₀ hx (by decide : 5 ≤ 8)).trans ((level_power hn).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hN (by decide)⟩))
  refine le_trans ?_ (show level N ^ 5 ≤ N by exact_mod_cast h₁)
  rw [show (5:ℕ) = 2+3 by decide,pow_add,show z^4 = (z^2)^2 by ring]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hz' 2) hm

theorem rectangle {N m R : ℕ} (hm : 1 ≤ m) (hn : N ≤ m*R) (F : ℕ → ℕ → ℝ) :
    (∑ n ∈ range N, (F (n % m) (n/m))^2) ≤ ∑ r ∈ range m, ∑ i ∈ range R, (F r i)^2 := by
  let g (n : ℕ) := (n % m,n/m)
  have hi : Set.InjOn g (range N : Set ℕ) := by
    intro i _ j _ he
    obtain ⟨h,h'⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div i m).symm.trans (by rw [h,h',Nat.mod_add_div])
  have hs : (range N).image g ⊆ (range m) ×ˢ (range R) := by
    apply image_subset_iff.mpr
    intro n h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hm).mpr ((mem_range.mp h).trans_le (hn.trans_eq (mul_comm _ _))))⟩
  rw [← sum_product']
  exact sum_le_sum_of_injOn g hi hs (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

theorem global_moment {N z m : ℕ} (hz : 1 ≤ z) (hm : 1 ≤ m) (hsmall : z^4*m ≤ N)
    (hl : (2:ℝ)^33 ≤ log N) {f : ℕ → Rule} (a : ∀ r, Model z (f r)) :
    ∑ n ∈ range N, (weight hz m a n)^2 ≤ (N:ℝ)*(log N)^260 := by
  let R := (N-1)/m + 1
  have hmN : m ≤ N := (Nat.le_mul_of_pos_left _ (one_le_pow₀ hz)).trans hsmall
  have hR : R ≤ N := by
    have := Nat.div_le_self (N-1) m
    unfold R
    omega
  have h₁ : N ≤ m * R := by
    have := Nat.lt_mul_div_succ (N-1) hm
    unfold R
    omega
  have h₂ : z^4 ≤ R :=
    Nat.le_of_mul_le_mul_right (hsmall.trans (h₁.trans_eq (mul_comm _ _))) hm
  have h₃ : (m:ℝ)*R ≤ 2*(N:ℝ) := by
    exact_mod_cast (show m*R ≤ 2*N by
      unfold R
      rw [Nat.mul_succ]
      have := Nat.mul_div_le (N-1) m
      omega)
  have row (r : ℕ) (_ : r ∈ range m) :
      (∑ i ∈ range R, (((a r).kern hz).weight i)^2) ≤ (R:ℝ)*(log N)^33 :=
    FreeMoment.moment (a r).even hz h₂ hR hl (a r).b
  refine (rectangle hm h₁ (fun r i => ((a r).kern hz).weight i)).trans
    ((sum_le_sum row).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
  have ht : 2 ≤ log N := le_trans (by norm_num) hl
  have ht' : 1 ≤ log N := by linarith
  calc
    _ ≤ 2*(N:ℝ)*(log N)^33 := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = (N:ℝ)*(2*(log N)^33) := by ring
    _ ≤ (N:ℝ)*(log N*(log N)^33) := by gcongr
    _ ≤ _ := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (by decide)) (Nat.cast_nonneg _)

theorem outside_weight {N : ℕ} {C U : ℝ} {D A : Finset ℕ} (F : ℕ → ℝ)
    (hs : SwapAveraging.Shape N D A) (ht : CharacterTransfer.Tests C N D A)
    (h₁ : lower U N ≤ Real.sqrt N) (hl : 1 ≤ Real.log N)
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    ∑ n ∈ A \ core U N A, F n ≤ Real.sqrt (lower U N * (tolerance C N + 1) *
      ∑ n ∈ range N, (F n)^2) := by
  let S := A \ core U N A
  have hsub : S ⊆ range N := by
    intro n hn
    exact mem_range.mpr (hs.2.1 n (mem_sdiff.mp hn).1).2.1
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  apply Real.le_sqrt_of_sq_le
  refine hh.trans ?_
  have hsize := WeightedCore.outside hs ht h₁ hl hb
  exact mul_le_mul hsize (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hsize)

theorem tail {C : ℝ} {N z m : ℕ} {D A : Finset ℕ} (hc : 0 ≤ C) (hn : 1 ≤ N)
    (hl : (2:ℝ)^33 ≤ log N) (hb : (smoothScale (C+264) N)^3 ≤ sqrt N)
    (hs : Shape N D A) (ht : Tests C N D A) (hz : 1 ≤ z) (hz' : z^2 ≤ level N)
    (hm : 1 ≤ m) (hm' : m ≤ level N ^ 3) {f : ℕ → Rule} (a : ∀ r, Model z (f r)) :
    ∑ n ∈ A \ core (C+264) N A, weight hz m a n ≤ 2*(N:ℝ)/(log N)^4 := by
  have h₁ : 1 ≤ log N := le_trans (by norm_num) hl
  have h₂ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₃ := (price (show 0 ≤ C+264 by positivity) h₁ h₂).1
  exact (outside_weight _ hs ht h₃ h₁ hb).trans
    (marked_tail hc h₁ h₂ (global_moment hz hm (small hn hz hz' hm') hl a))

end
end FreeTail
