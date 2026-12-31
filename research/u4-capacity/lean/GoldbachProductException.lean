import GoldbachProductBand

/-!
# One exceptional set protects every selected class against the unbalanced tail
-/

namespace ProductException
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open CommonErrors LocalTransfer DivisorMoments FreeTarget FreeRows
open MarkedUniform (levelZ)

def exceptional (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  high N (fun n => (log N)^110 * flag (RowRare.outside C N A) n)

theorem algebra {L x : ℝ} (hl : 1 ≤ L) (hx : 0 ≤ x) :
    (L^110)^2 * (2*x/L^268) ≤ 2^31*x/L^35 := by
  have hp := zero_lt_one.trans_le hl
  rw [← pow_mul,show 268 = 110*2+48 by decide,pow_add,div_mul_eq_div_div_swap,
    mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < L^35)
    (pow_le_pow_right₀ hl (show 35 ≤ 48 by decide))).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (2:ℝ) ≤ 2^31) hx) (by positivity)

theorem size {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((exceptional C N A).card:ℝ) ≤ unitError N := by
  filter_upwards [max_bound,scale_bound (C+264),ProfileSquares.asymptotics] with N hw hb h
  intro D A hs ht
  let R := RowRare.outside C N A
  have hh : ∑ n ∈ range N, flag R n ^ 2 ≤ (R.card:ℝ) := by
    simp only [flag,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2)
  have h₁ := hh.trans (RowRare.size hc h.1 h.2.1 hs ht hb)
  apply hw
  simp only [mul_pow,← mul_sum]
  exact (mul_le_mul_of_nonneg_left h₁ (sq_nonneg ((log N)^110))).trans
    (algebra h.2.1 (Nat.cast_nonneg N))

set_option maxRecDepth 4096 in
theorem few {C : ℝ} {N m d : ℕ} {D A : Finset ℕ} (hs : Shape N D A)
    (hd : d < N) (hgood : d ∉ exceptional C N A) (hl : 1 ≤ log N)
    (hm : 1 ≤ m) (hx : m ≤ level N ^ 2) (ht : tau m ≤ (log N)^22) :
    ((slice m d (RowRare.outside C N A)).card:ℝ) ≤ N/(log N)^113/m := by
  have h := CommonErrors.safe hd hgood hm hx ht
  have hp := zero_lt_one.trans_le hl
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he := CommonErrors.count m d N (RowRare.outside C N A)
    (fun n hn => (hs.2.1 n (mem_sdiff.mp hn).1).2.1)
  simp only [LocalTransfer.cost,← mul_sum] at h
  unfold LocalTransfer.cost at he
  rw [he] at h
  rw [← mul_le_mul_iff_right₀ (pow_pos hp 110)]
  refine h.trans_eq ?_
  unfold rate
  field_simp

end
end ProductException
