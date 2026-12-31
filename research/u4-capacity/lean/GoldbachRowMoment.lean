import GoldbachTilt

/-!
# From progression bounds up to N^(1/16) to a full exponential moment
-/

namespace RowMoment
open Filter Finset Real PrimeTilt ProfileDivisors EulerCover CharacterTransfer
open scoped Classical
noncomputable section

def controls (N : ℕ) (S : Finset ℕ) (H : ℝ) :=
  ∀ m ∈ rows N, (m.totient:ℝ) * ReflectedCounts.size N m S ≤ H

theorem weighted {N : ℕ} {S : Finset ℕ} {H : ℝ} (hs : ∀ n ∈ S, n < N)
    (h : controls N S H) (w : ℕ → ℝ) (hw : ∀ m, 0 ≤ w m) :
    ∑ n ∈ S, credit N w n ≤ cost N w * H := by
  rw [cost,sum_mul]
  unfold credit
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hf : S.filter (fun n => m ∣ N-n) = ReflectedCounts.atMod N m S := by
    ext n
    by_cases hn : n ∈ S
    · rw [mem_filter,ReflectedCounts.mem_at (hs n hn).le]
    simp [ReflectedCounts.atMod,fiber,hn]
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul,mul_comm]
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (mem_Icc.mp hm).1)
  have hh := mul_le_mul_of_nonneg_left (h m hm) (div_nonneg (hw m) hp.le)
  rwa [← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hh

theorem geom (M : ℕ) : (∑ j ∈ range M, exp (-(j:ℝ))) ≤ 2 := by
  have h : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  calc
    _ ≤ ∑ j ∈ range M, ((1:ℝ)/2)^j := by
      refine sum_le_sum fun j _ => ?_
      rw [show -(j:ℝ) = (j:ℝ) * (-1) by ring,Real.exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le h _
    _ ≤ _ := by
      rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num)]
      linarith only [pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) M]

theorem dominate {N n : ℕ} {B : ℝ} {b : ℕ → ℝ} (hl : 0 < Real.log N) (hx : 1 ≤ level N)
    (hb : 0 ≤ B) (hf : bounded N B b) (hn : n < N) :
    exp (size b (N-n)) ≤ ∑ j ∈ range (N+2), exp (span B - j) *
      credit N (EulerCover.row N (factor B N j b)) n := by
  obtain ⟨j,hj,h⟩ := witness hl hx hb hf (Nat.sub_pos_of_lt hn) (Nat.sub_le N n)
  have hn₀ (i : ℕ) (_ : i ∈ range (N+2)) : 0 ≤ exp (span B - i) *
      credit N (EulerCover.row N (factor B N i b)) n :=
    mul_nonneg (exp_pos _).le (sum_nonneg fun m _ =>
      ite_nonneg (EulerCover.nonneg (factor_pos hl hb hf i) m) le_rfl)
  refine le_trans ?_ (single_le_sum hn₀ hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le)
  rw [← Real.exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem moment (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < Real.log N → 1 ≤ level N →
      ∀ S : Finset ℕ, (∀ n ∈ S, n < N) → ∀ H : ℝ, 0 ≤ H → controls N S H →
      ∀ b : ℕ → ℝ, bounded N B b →
      ∑ n ∈ S, exp (size b (N-n)) ≤ K * H * exp (mean N b) := by
  obtain ⟨M,_,hm⟩ := bill
  refine ⟨2*exp (fee M B + span B),by positivity,fun N hl hx S hs H hH h b hf => ?_⟩
  refine (sum_le_sum (fun n hn => dominate hl hx hB hf (hs n hn))).trans ?_
  rw [sum_comm]
  let Z := exp (fee M B + span B) * H * exp (mean N b)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (geom (N+2))
    (show 0 ≤ Z by unfold Z; positivity)).trans_eq (by unfold Z; ring))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sum]
  have hc := weighted hs h _ (EulerCover.nonneg (factor_pos hl hB hf j))
  refine (mul_le_mul_of_nonneg_left (hc.trans
    (mul_le_mul_of_nonneg_right (hm N hl B hB b hf j) hH)) (exp_pos _).le).trans_eq ?_
  unfold Z
  simp only [Real.exp_sub,Real.exp_add,Real.exp_neg]
  ring

end
end RowMoment
