import GoldbachPeelTail

/-!
# Uniform error for all marked rows through a point outside the exceptional set
-/

namespace PeelWeighted
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open CommonErrors LocalTransfer DivisorMoments FreeTarget FreeRows RowRare
open MarkedUniform (levelZ)

theorem tail {C : ℝ} {N m d : ℕ} {D A : Finset ℕ} (hs : Shape N D A)
    (hd : d < N) (hgood : d ∉ PeelTail.exceptional C N A)
    (hn : 1 ≤ N) (hl : (2:ℝ)^33 ≤ log N) (hm : 1 ≤ m)
    (hx : m ≤ level N ^ 2) (ht : tau m ≤ (log N)^22)
    (hz : 1 ≤ levelZ N) (hz' : levelZ N ^ 2 ≤ level N)
    {f : Rule} (a : Model (levelZ N) f) :
    (∑ n ∈ outside C N A, rowWeight (d % m) m (a.kern hz) n) ≤ SliceTail.err N / m := by
  let R := outside C N A
  let F := rowWeight (d % m) m (a.kern hz)
  have hh : 2 ≤ log N := le_trans (by norm_num) hl
  have h₀ : 1 ≤ log N := by linarith
  have hp := zero_lt_one.trans_le h₀
  have h₁ := PeelTail.few hs hd hgood h₀ hm hx ht
  have h₂ := RowSquares.single hz hm (FreeTail.small hn hz hz'
    (hx.trans (pow_le_pow_right₀ ((one_le_pow₀ hz).trans hz') (by decide : 2 ≤ 3))))
      hl a (d % m)
  have hi : slice m d R ⊆ range N := fun n h =>
    mem_range.mpr (hs.2.1 n (mem_sdiff.mp (mem_filter.mp h).1).1).2.1
  have he : ∑ n ∈ R, F n = ∑ n ∈ slice m d R, F n := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro n h h'
    exact ite_eq_right (fun hn => h' (mem_filter.mpr ⟨h,hn⟩))
  have h₃ := sum_mul_sq_le_sq_mul_sq (slice m d R) (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← he] at h₃
  have h₄ := (sum_le_sum_of_subset_of_nonneg (f:=fun n => (F n)^2) hi
    (fun _ _ _ => sq_nonneg _)).trans h₂
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  unfold SliceTail.err
  apply le_of_sq_le_sq _ (by positivity)
  refine h₃.trans ((mul_le_mul h₁ h₄ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  have h₅ : (2:ℝ) ≤ (log N)^4 := hh.trans (le_self_pow₀ h₀ (by decide))
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg N)) (by positivity))
        (Nat.cast_nonneg m)) (by positivity)).trans_eq ?_
  field_simp

end
end PeelWeighted
