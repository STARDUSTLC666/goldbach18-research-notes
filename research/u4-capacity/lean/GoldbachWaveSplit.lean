import GoldbachWaveChord

/-!
# A rotation variance bound using only low frequencies and short moves
-/

namespace WaveSplit
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ZMod WaveFourier

variable {n : ℕ} [NeZero n]

theorem chord {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u-1‖^2 = 2 - 2*u.re := by
  have h : u.re*u.re + u.im*u.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_pow]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linarith only [h]

theorem far {k : ZMod n} {m : ℕ} (hh : 4 ≤ (m:ℝ)*‖stdAddChar k-1‖) :
    (m:ℝ) ≤ ∑ s ∈ range m, ‖stdAddChar ((s:ZMod n)*k)-1‖^2 := by
  have hu := modulus k
  have hp : 0 < ‖stdAddChar k-1‖ :=
    pos_of_mul_pos_right (by linarith only [hh] : 0 < (m:ℝ)*‖stdAddChar k-1‖)
      (Nat.cast_nonneg _)
  have ht : 2 * (ArcKernel.kernel m (stdAddChar k)).re ≤ (m:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [hh,ArcDisk.decay hu m,mul_le_mul_of_nonneg_right
      (Complex.re_le_norm (ArcKernel.kernel m (stdAddChar k))) hp.le]
  have hs (s : ℕ) :
      ‖stdAddChar ((s:ZMod n)*k)-1‖^2 = 2 - 2*((stdAddChar k)^s).re := by
    rw [chord (modulus _),← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  simp_rw [hs]
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← Complex.re_sum]
  unfold ArcKernel.kernel at ht
  linarith only [ht]

theorem split (f g : ZMod n → ℂ) {L b : ℝ} (hl : 0 < L)
    (low : ∀ k : ZMod n, (k.val:ℝ) ≤ L/16 ∨ ((-k).val:ℝ) ≤ L/16 →
      ‖ft f k‖ ≤ b*‖ft g k‖) (k : ZMod n) :
    let m := WaveChord.length n L
    (m:ℝ)*‖ft f k‖^2 ≤ m*b^2*‖ft g k‖^2 +
      ∑ s ∈ range m, ‖ft (shift f (s:ZMod n)) k‖^2 := by
  intro m
  by_cases h : (k.val:ℝ) ≤ L/16 ∨ ((-k).val:ℝ) ≤ L/16
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (low k h) 2)
      (Nat.cast_nonneg _)
  push Not at h
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have he := mul_le_mul_of_nonneg_right (far (WaveChord.large hl h.1 h.2))
    (sq_nonneg ‖ft f k‖)
  rw [sum_mul] at he
  exact he.trans_eq (sum_congr rfl fun s _ => by rw [WaveFourier.translate,norm_mul,mul_pow])

theorem estimate (f g : ZMod n → ℂ) {L b r : ℝ} (hl : 0 < L)
    (hg : ∀ t, ‖g t‖ ≤ 1)
    (low : ∀ k : ZMod n, (k.val:ℝ) ≤ L/16 ∨ ((-k).val:ℝ) ≤ L/16 →
      ‖ft f k‖ ≤ b*‖ft g k‖)
    (small : ∀ s ∈ range (WaveChord.length n L), ∀ t, ‖shift f (s:ZMod n) t‖ ≤ r) :
    ∑ t, ‖f t‖^2 ≤ n*(b^2 + r^2) := by
  let m := WaveChord.length n L
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (WaveChord.pos n hl)
  have h := sum_le_sum (s:=univ) (fun k _ => split f g hl low k)
  rw [sum_add_distrib,← mul_sum,← mul_sum,plancherel,plancherel,
    sum_comm (s:=univ) (t:=range m)] at h
  have hs : ∀ s ∈ range m,
      (∑ k, ‖ft (shift f (s:ZMod n)) k‖^2) ≤ n*((n:ℝ)*r^2) := by
    intro s hs
    rw [plancherel]
    apply mul_le_mul_of_nonneg_left _ hn.le
    refine (sum_le_sum (s:=univ) fun t _ => pow_le_pow_left₀ (norm_nonneg _)
      (small s hs t) 2).trans_eq ?_
    simp [ZMod.card]
  have hh := sum_le_sum hs
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  have he : ∑ t, ‖g t‖^2 ≤ (n:ℝ) := by
    refine (sum_le_sum (s:=univ) fun t _ => pow_le_pow_left₀ (norm_nonneg _)
      (hg t) 2).trans_eq ?_
    simp [ZMod.card]
  apply le_of_mul_le_mul_left _ (mul_pos hm hn)
  linarith only [h,hh,mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ m*b^2*n by positivity)]

end
end WaveSplit
