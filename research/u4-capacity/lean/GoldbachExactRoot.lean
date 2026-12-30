import GoldbachSmoothLane

/-!
# Test the prescribed progression at exactly the square-root tolerance
-/

namespace ExactRoot
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests
  RestrictedStock FineScale PairedBound CharacterTransfer ResidueSwap SmoothStock
  SwapAveraging SemiprimeReduction ShortStock LocalWeight TwistBoost SingleProgression
  SmoothTransfer SmoothWindow LaneBound MaskCapacity FixedCapacity PairedAsymptotic
open scoped Classical
noncomputable section

theorem alternative (k : ℕ) :
    ∃ J : ℝ, 0 < J ∧
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ root N/100 →
      ∀ m : ℕ, legal N m →
        Far N k (multiple N m) ∨ ∃ S T, Shape N S T ∧ Tests 0 N S T ∧ placed N (fun n => m ∣ N-n) S T ∧
          volume N ≤ J*ell N*(m.totient:ℝ)*S.card := by
  obtain ⟨K,hK,h⟩ := SmoothWindow.every k
  let W := 200*(2048+K^2)
  have hw₀ : 1 ≤ W := by unfold W; nlinarith
  have hw₁ : 0 < W := by linarith
  refine ⟨32768*W,by positivity,?_⟩
  filter_upwards [h,SmoothStock.supply,conditions,grow₂.eventually (eventually_ge_atTop 1),SmoothTransfer.background (by norm_num : (0:ℝ)<1) K,legal_size,
    grow.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with N ha hs hc he hb hn hl hn'
  intro hr m hm
  refine or_iff_not_imp_left.mpr fun hz => ?_
  have hm' : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm.1
  have : NeZero m := ⟨by omega⟩
  have hu := below hm' (hm.2.2.trans hn.2.1)
  obtain ⟨A,D,hh,hA,hD,hsmall⟩ := hs (multiple N m) K hK (ha _ hu (closed N m) hz)
  let R := (W*ell N)⁻¹
  have he' : 0 < ell N := by linarith
  have hR : 0 ≤ R := by unfold R; positivity
  have hR' : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hw₀ he)
  have hid : W*ell N*R = 1 := mul_inv_cancel₀ (by positivity)
  have hE : R*(2*SmoothStock.budget N K) = root N/100 := by
    unfold R W SmoothStock.budget SmoothStock.rate
    field_simp
    ring
  have hw := SingleProgression.weight (by linarith : 0 < L N) hn.2.2 hm hh hb.2.1 hb.2.2.1 hb.2.2.2.2.2
  obtain ⟨v,hv,hb'⟩ := RestrictedStock.base hh
  have hclose : close (root N) (2*SmoothStock.budget N K) A D (hit N m) (fun i => hit N m i*v) := by
    intro q _ χ hq
    have hmq : multiple N m (m*q) := ⟨q,NeZero.pos q,hq,dvd_refl _⟩
    have hg := LocalWeight.single hm.2.1 χ hmq hb'
    simp only [mul_one] at hg
    exact hg
  have hw' : ∀ n : ℕ, hit N m n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    unfold hit
    split <;> simp
  let u := fun n => R*hit N m n
  have hu' : ∀ n, u n ∈ Set.Icc (0:ℝ) 1 := by
    intro n
    exact ⟨mul_nonneg hR (hw' n).1,(mul_le_of_le_one_right hR (hw' n).2).trans hR'⟩
  have hq := Dilution.scale_close hR hclose
  rw [hE] at hq
  have hm₁ : mass A u = R*mass A (hit N m) := by unfold mass u; rw [mul_sum]
  have hm₂ : 6*(root N/100) ≤ mass A u := by
    rw [← hE,hm₁]
    linarith only [mul_le_mul_of_nonneg_left hw.2 hR,
      mul_le_mul_of_nonneg_left hb.2.1 hR]
  have htest : 21*(root N/100) ≤ tolerance 0 N := by
    change _ ≤ root N * L N^(0:ℝ)
    rw [Real.rpow_zero]
    linarith [hn.2.2]
  obtain ⟨S,T,hS,hT,hd,hsize⟩ :=
    flexible (g:=fun n => m ∣ N-n) (by exact_mod_cast hn') hl hc.1 hc.2 hsmall hh hA hD hu' hv
      (fun _ h h' => supported hm.1 hm.2.2 hn.1 h (right_ne_zero_of_mul h'))
      hq hr hm₂ le_rfl htest
  refine ⟨S,T,hS,hT,hd,?_⟩
  have hm₃ : mass A (hit N m) ≤ 2*(W*ell N)*S.card := by
    have hh' : W*ell N*mass A u = mass A (hit N m) := by rw [hm₁,← mul_assoc,hid,one_mul]
    linarith only [hh',mul_le_mul_of_nonneg_left hsize (show 0 ≤ W*ell N by positivity)]
  linarith only [hw.1,mul_le_mul_of_nonneg_left hm₃ (Nat.cast_nonneg (α:=ℝ) m.totient)]

end
end ExactRoot
