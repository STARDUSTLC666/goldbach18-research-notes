import GoldbachWaveFourier

/-!
# Spacing of the character phases and a choice of translation length
-/

namespace WaveChord
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ZMod WaveFourier

variable {n : ℕ} [NeZero n]

def rot (a : ℝ) := Complex.exp (Complex.I * (a:ℂ))

theorem unit (a : ℝ) : ‖rot a‖ = 1 := by
  simp [rot,Complex.norm_exp]

theorem close (a : ℝ) (h : 0 ≤ a) : ‖rot a - 1‖ ≤ a := by
  simpa [rot,Real.norm_eq_abs,abs_of_nonneg h] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=a))

theorem formula (s : ℕ) :
    stdAddChar (s:ZMod n) = rot (2*π*s/n) := by
  rw [stdAddChar_apply,toCircle_natCast,rot]
  push_cast
  congr 1
  ring

theorem lower (k : ZMod n) (hk : 2*k.val ≤ n) :
    4*(k.val:ℝ) ≤ n * ‖stdAddChar k - 1‖ := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hl : 2*(k.val:ℝ) ≤ n := by exact_mod_cast hk
  have hu : π*k.val/n ≤ π/2 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
  have hh : 2/π*(π*k.val/n) ≤ Real.sin (π*k.val/n) := Real.mul_le_sin (by positivity) hu
  have he : stdAddChar k = rot (2*π*k.val/n) := by
    simpa using (formula (n:=n) k.val)
  rw [he,rot,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*π*k.val/n/2=π*k.val/n by ring]
  calc
    _ = (n:ℝ) * (2*(2/π*(π*k.val/n))) := by have := pi_pos;field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans (le_abs_self _)) hn.le

def length (n : ℕ) (L : ℝ) := ⌈16*n/L⌉₊

theorem pos (n : ℕ) [NeZero n] {L : ℝ} (hl : 0 < L) : 0 < length n L :=
  Nat.ceil_pos.mpr (by have := NeZero.pos n;positivity)

theorem small {L : ℝ} (hl : 0 < L) {s : ℕ} (hs : s ∈ range (length n L)) :
    2*π*s/n ≤ 128/L := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht : (s:ℝ) < 16*n/L := Nat.lt_ceil.mp (mem_range.mp hs)
  rw [div_le_div_iff₀ hn hl]
  have hπ : 2*π ≤ 8 := by linarith only [Real.pi_lt_four]
  linarith only [mul_le_mul_of_nonneg_right hπ
    (show (0:ℝ) ≤ s*L by positivity),(lt_div_iff₀ hl).mp ht]

theorem large {L : ℝ} (hl : 0 < L) {k : ZMod n}
    (h₁ : L/16 < k.val) (h₂ : L/16 < (-k).val) :
    4 ≤ (length n L:ℝ)*‖stdAddChar k - 1‖ := by
  have ha (j : ZMod n) (hj : L/16 < j.val) (ht : 2*j.val ≤ n) :
      4 ≤ (length n L:ℝ)*‖stdAddChar j-1‖ := by
    have hu : 16*(n:ℝ)/L ≤ length n L := Nat.le_ceil _
    apply le_of_mul_le_mul_right _ hl
    linarith only [hj,lower j ht,mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hl).mp hu) (norm_nonneg (stdAddChar j-1))]
  by_cases ht : 2*k.val ≤ n
  · exact ha k h₁ ht
  have : NeZero k := ⟨by intro hk; simp [hk] at ht⟩
  have hw : 2*(-k).val ≤ n := by
    rw [val_neg_of_ne_zero]
    omega
  have he := ha (-k) h₂ hw
  rwa [negative,← map_one (starRingEnd ℂ),← map_sub,RCLike.norm_conj] at he

end
end WaveChord
