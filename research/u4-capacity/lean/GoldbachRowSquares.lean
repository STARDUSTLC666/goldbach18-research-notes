import GoldbachRowRare

/-!
# Summing the restricted second moments across all moduli
-/

namespace RowSquares
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RowIncidence FreeTarget FreeRows
open MarkedUniform (levelZ)

theorem single {N z m : ℕ} (hz : 1 ≤ z) (hm : 1 ≤ m) (hsmall : z^4*m ≤ N)
    (hl : (2:ℝ)^33 ≤ log N) {f : Rule} (a : Model z f) (r : ℕ) :
    (∑ n ∈ range N, (rowWeight r m (a.kern hz) n)^2) ≤
      2*N*(log N)^33 / m := by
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
  let S := (range N).filter (fun n => n % m = r)
  let F := fun i => ((a.kern hz).weight i)^2
  have hi : Set.InjOn (fun n => n/m) (S : Set ℕ) := by
    intro i hh j hj he
    change i/m = j/m at he
    have he' := (mem_filter.mp hh).2.trans (mem_filter.mp hj).2.symm
    exact (Nat.mod_add_div i m).symm.trans (by rw [he',he,Nat.mod_add_div])
  have hsub : S.image (fun n => n/m) ⊆ range R := by
    apply image_subset_iff.mpr
    intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
      ((mem_range.mp (mem_filter.mp hn).1).trans_le (h₁.trans_eq (mul_comm _ _))))
  have hh : (∑ n ∈ range N, (rowWeight r m (a.kern hz) n)^2) =
      ∑ n ∈ S, F (n/m) := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    unfold rowWeight F
    split <;> simp
  rw [hh]
  refine (sum_le_sum_of_injOn (g:=F) _ hi hsub (fun _ _ => le_rfl)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (FreeMoment.moment a.even hz h₂ hR hl a.b).trans ?_
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hp,mul_comm _ (m:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₃ (pow_nonneg (Real.log_natCast_nonneg _) _)

theorem sum_sq {N z : ℕ} (hn : 1 ≤ N) (hz : 1 ≤ z) (hz' : z^2 ≤ level N)
    (hl : (2:ℝ)^33 ≤ log N) {I : Finset ℕ} (hi : I ⊆ mods N)
    (r : ℕ → ℕ) {f : ℕ → Rule} (a : ∀ m, Model z (f m)) :
    (∑ m ∈ I, ∑ n ∈ range N, (rowWeight (r m) m ((a m).kern hz) n)^2) ≤
      N*(log N)^36 := by
  have ht : 4 ≤ log N := le_trans (by norm_num) hl
  have hl' : 1 ≤ log N := by linarith
  have hs : I ⊆ Icc 1 N := fun m h => mem_Icc.mpr
    ⟨(mem_Icc.mp (hi h)).1, (mem_Icc.mp (hi h)).2.trans (range_bound hn).1⟩
  have hsum : (∑ m ∈ I, (m:ℝ)⁻¹) ≤ 1+log N := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    rw [← EulerBounds.harmonic_sum]
    exact harmonic_le_one_add_log N
  have h (m : ℕ) (h : m ∈ I) :
      (∑ n ∈ range N, (rowWeight (r m) m ((a m).kern hz) n)^2) ≤
        2*N*(log N)^33 * (m:ℝ)⁻¹ := by
    obtain ⟨hm,hm'⟩ := mem_Icc.mp (hi h)
    have hx := (one_le_pow₀ hz).trans hz'
    rw [← div_eq_mul_inv]
    exact single hz hm (FreeTail.small hn hz hz'
      (hm'.trans (pow_le_pow_right₀ hx (by decide : 2 ≤ 3)))) hl (a m) (r m)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have h₁ : 2*(1+log N) ≤ (log N)^3 := by
    refine le_trans ?_ (pow_le_pow_right₀ hl' (by decide : 2 ≤ 3))
    nlinarith
  rw [show 2*(N:ℝ)*log N^33*(1+log N) = N*(log N^33*(2*(1+log N))) by ring,
    show (36:ℕ) = 33+3 by decide,pow_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) (by positivity)

end
end RowSquares
