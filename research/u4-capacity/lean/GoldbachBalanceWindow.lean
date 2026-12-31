import GoldbachBalanceSieve

/-!
# A finite-interval bound for any short periodic expansion
-/

namespace BalanceWindow
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open ProductSeries ProductTransfer ProductException LocalTransfer DivisorMoments RowRare

theorem periodic {P B Q : ℕ} {f : ℕ → ℝ} (h : series P B Q f) : PeriodicAt P f := by
  obtain ⟨ι,I,g,_,he,hu⟩ := h
  intro a b e
  rw [he,he]
  apply sum_congr rfl
  intro i hi
  obtain ⟨_,q,_,_,hq,hp⟩ := hu i hi
  exact hp a b (e.of_dvd hq)

theorem squares {P m r N : ℕ} {f : ℕ → ℝ} (hp : 0 < P) (hm : 1 ≤ m)
    (hr : r < m) (hc : m.Coprime P) (h : series P (level N) (level N) f) :
    ∑ n ∈ range N, (onRow m r f n)^2 ≤
      N * (mean P (fun n => (f n)^2) / m) + (m:ℝ)*(level N:ℝ)^4 := by
  let g := fun n => (f n)^2
  have hf : PeriodicAt P g := periodic (square h)
  have ht := on_row (square h) hm r
  have he : (fun n => (onRow m r f n)^2) = onRow m r g := by
    funext n
    unfold onRow g
    split <;> simp
  have hi := interval ht (Nat.mul_pos hm hp) N (p:=1) (fun _ _ _ => Nat.coprime_one_left _)
  change (∑ n ∈ range N, (onRow m r g) (1*n)) ≤
    N * mean (m*P) (onRow m r g) + _ at hi
  simp only [one_mul] at hi
  rw [row_mean hp hm hr hc hf] at hi
  simp_rw [show ∀ n, (onRow m r f n)^2 = onRow m r g n from fun n => congrFun he n]
  refine hi.trans (add_le_add le_rfl ?_)
  push_cast
  exact le_of_eq (by ring)

theorem bound {P m r N : ℕ} {f : ℕ → ℝ} (hp : 0 < P) (hm : 1 ≤ m)
    (hr : r < m) (hc : m.Coprime P) (hl : 1 ≤ log N)
    (h : series P (level N) (level N) f) (hh : mean P (fun n => (f n)^2) ≤ (log N)^75)
    (h₁ : (m:ℝ) ≤ (level N:ℝ)^2) (hn : 1 ≤ N) :
    ∑ n ∈ range N, (onRow m r f n)^2 ≤ 2 * N * (log N)^75 / m := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have he : (m:ℝ) * (level N:ℝ)^4 ≤ (N:ℝ) / m := by
    rw [le_div_iff₀ hm']
    calc
      _ = (m:ℝ)^2 * (level N:ℝ)^4 := by ring
      _ ≤ ((level N:ℝ)^2)^2 * (level N:ℝ)^4 := by gcongr
      _ = (level N:ℝ)^8 := by ring
      _ ≤ sqrt N := level_power hn
      _ ≤ (N:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀
        (by exact_mod_cast hn) (by decide)⟩
  refine (squares hp hm hr hc h).trans ?_
  have hv : (N:ℝ)/m ≤ N * (log N)^75 / m :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hl)) hm'.le
  refine (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hm'.le)
    (Nat.cast_nonneg _)) (he.trans hv)).trans_eq ?_
  ring


theorem tail {C : ℝ} {N m d P : ℕ} {D A : Finset ℕ} {f : ℕ → ℝ} (hs : Shape N D A)
    (hd : d < N) (hgood : d ∉ exceptional C N A)
    (hn : 1 ≤ N) (hl : 2 ≤ log N) (hm : 1 ≤ m)
    (hx : m ≤ level N ^ 2) (ht : tau m ≤ (log N)^22)
    (hp : 0 < P) (hc : m.Coprime P) (h : series P (level N) (level N) f)
    (hμ : mean P (fun n => (f n)^2) ≤ (log N)^75) :
    (∑ n ∈ outside C N A, onRow m (d % m) f n) ≤ SliceTail.err N / m := by
  let T := outside C N A
  let F := onRow m (d % m) f
  have h₀ : 1 ≤ log N := by linarith
  have h₁ := ProductException.few hs hd hgood h₀ hm hx ht
  have h₂ := bound hp hm (Nat.mod_lt d hm) hc h₀ h hμ (by exact_mod_cast hx) hn
  have hi : slice m d T ⊆ range N := fun n he =>
    mem_range.mpr (hs.2.1 n (mem_sdiff.mp (mem_filter.mp he).1).1).2.1
  have he : ∑ n ∈ T, F n = ∑ n ∈ slice m d T, F n := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro n h h'
    exact ite_eq_right (fun hn => h' (mem_filter.mpr ⟨h,hn⟩))
  have h₃ := sum_mul_sq_le_sq_mul_sq (slice m d T) (fun _ => (1:ℝ)) F
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← he] at h₃
  have h₄ := (sum_le_sum_of_subset_of_nonneg (f:=fun n => (F n)^2) hi
    (fun _ _ _ => sq_nonneg _)).trans h₂
  unfold SliceTail.err
  have := zero_lt_one.trans_le h₀
  apply le_of_sq_le_sq _ (by positivity)
  exact h₃.trans ((mul_le_mul h₁ h₄ (sum_nonneg fun _ _ => sq_nonneg _)
    (by positivity)).trans (ProductTail.error (Nat.cast_pos.mpr hm) hl))

end
end BalanceWindow
