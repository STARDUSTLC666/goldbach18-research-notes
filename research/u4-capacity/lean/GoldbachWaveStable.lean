import GoldbachWaveGram

/-!
# Uniform lower and upper bounds for arbitrary complex amplitudes on a sharp disk
-/

namespace WaveStable
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WavePrune WaveExact ArcKernel OrbitOdd

variable {q H : ℕ} [NeZero q] {S : Finset ℕ} {z : ℂ} {δ : ℝ}

def energy (q : ℕ) [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) (δ : ℝ) :=
  ∑ χ ∈ ArcDisk.disk q z δ, mass S a χ

omit [NeZero q] in
theorem nn (S : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) : 0 ≤ mass S a χ := by
  unfold mass
  positivity

theorem envelope (ho : Odd q) (hz : ‖z‖ = 1) (hd : 0 < δ) (hh : 4 ≤ H*δ)
    (S : Finset ℕ) (a : ℕ → ℂ) :
    ∑ χ ∈ oddSet q, ArcTriple.weight H (tag χ z)*mass S a χ ≤
      2*(H:ℝ)^3 * energy q S a z δ +
      H/2 * ∑ χ ∈ oddSet q, ‖kernel H (tag χ z)‖^2*mass S a χ := by
  rw [energy,ArcDisk.disk,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun χ _ => ?_
  have hp := norm_tag ho χ hz
  refine (mul_le_mul_of_nonneg_right (ArcTriple.major (H:=H) (tag χ z)) (nn S a χ)).trans ?_
  by_cases he : ‖χ (2:ZMod q)-z‖ ≤ δ
  · rw [ite_eq_left he]
    have ha := mul_le_mul (ArcDisk.bound hp (2*H))
      (pow_le_pow_left₀ (norm_nonneg _) (ArcDisk.bound hp H) 2) (sq_nonneg _) (by positivity)
    have hb : ‖kernel (2*H) (tag χ z)‖ * ‖kernel H (tag χ z)‖^2 ≤ 2*(H:ℝ)^3 := by
      push_cast at ha
      exact ha.trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_right hb (nn S a χ)).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (nn _ _ _)))
  rw [ite_eq_right he,mul_zero,zero_add,← mul_assoc]
  have ha : δ ≤ ‖tag χ z - 1‖ := by rw [distance χ hz];exact (lt_of_not_ge he).le
  have hb : ‖kernel (2*H) (tag χ z)‖ ≤ H/2 := by
    have ht := (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (ArcDisk.decay hp (2*H))
    apply le_of_mul_le_mul_right _ hd
    linarith only [ht,hh]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    (nn S a χ)


theorem lower (h : Clean q (2*H) S) (ho : Odd q) (hz : ‖z‖ = 1) (hd : 0 < δ)
    (hh : 4 ≤ H*δ) (hg : H*δ ≤ 5) (a : ℕ → ℂ) :
    δ * mainTerm q S a ≤ 20 * energy q S a z δ := by
  have hp : 0 < (H:ℝ) := pos_of_mul_pos_left (by linarith only [hh] : 0 < H*δ) hd.le
  have he := envelope ho hz hd hh S a
  rw [WaveGram.cubic h ho hz a le_rfl,WaveGram.quadratic h ho hz a (by omega)] at he
  have hn : 0 ≤ energy q S a z δ := sum_nonneg fun _ _ => nn _ _ _
  have hi : mainTerm q S a ≤ 4*H*energy q S a z δ := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith only [he]
  linarith only [mul_le_mul_of_nonneg_left hi hd.le,mul_le_mul_of_nonneg_right hg hn]

theorem upper (h : Clean q (2*H) S) (ho : Odd q) (hz : ‖z‖ = 1) (hd : 0 < δ)
    (hh : 4 ≤ H*δ) (a : ℕ → ℂ) : energy q S a z δ ≤ 8*δ*mainTerm q S a := by
  let J := ⌈1/(2*δ)⌉₊
  have hj : 1 ≤ J := Nat.ceil_pos.mpr (by positivity)
  have hp : (0:ℝ) < J := Nat.cast_pos.mpr hj
  have hg : 1 ≤ (J:ℝ)*(2*δ) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hu : J ≤ 2*H := Nat.ceil_le.mpr (by
    rw [div_le_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hh])
  have hi (χ : DirichletCharacter ℂ q) (hχ : χ ∈ ArcDisk.disk q z δ) :
      (J:ℝ)^2 ≤ 4*‖kernel J (tag χ z)‖^2 := by
    refine amplify (norm_tag ho χ hz) fun j hj' => ?_
    rw [distance χ hz]
    have ht : (j:ℝ) < 1/(2*δ) := Nat.lt_ceil.mp (mem_range.mp hj')
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*δ)).mp ht,
      mul_le_mul_of_nonneg_left (mem_filter.mp hχ).2 (Nat.cast_nonneg (α:=ℝ) j)]
  have hb : (J:ℝ)^2 * energy q S a z δ ≤ 4*((J:ℝ)*mainTerm q S a) := by
    rw [← WaveGram.quadratic h ho hz a hu,energy,mul_sum,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show ArcDisk.disk q z δ ⊆ oddSet q from filter_subset _ _)
      (fun χ _ _ => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (nn _ _ _))))
    refine sum_le_sum fun χ hχ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hi χ hχ) (nn _ _ _)
  have ht : 0 ≤ mainTerm q S a := mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hb,mul_le_mul_of_nonneg_right hg (mul_nonneg hp.le ht)]

end
end WaveStable
