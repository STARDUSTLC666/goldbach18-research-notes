import GoldbachArcFlat

/-!
# Uniform lower and upper bounds for the number of odd characters in each disk
-/

namespace ArcSize
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcFlat ArcDisk OrbitSquare ProfileDivisors OrbitBand MaskCapacity

theorem sharp {N q : ℕ} [NeZero q] (hn : 1 ≤ N) (hq : sqrt N < q)
    (ho : Odd q) (ht : 2 < q) {z : ℂ} (hz : ‖z‖ = 1)
    {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) (hh : 160 ≤ δ*log N) :
    δ*q.totient ≤ 40*((disk q z δ).card:ℝ) ∧
    ((disk q z δ).card:ℝ) ≤ 6*δ*q.totient := by
  constructor
  · obtain ⟨H,hp,h₁,h₂,hw⟩ := ArcRecover.choose hd hl hh
    have ha := ArcTriple.lower ho ∅ {1} hz (le_refl (0:ℝ)) (H:=H)
      (fun j hj he => powers hn hq _ (hw j hj) he)
    have hb := ArcTriple.upper ho ∅ {1} hz hd h₁
    have he := exact_total hn hq ho hz (H:=H)
      (fun j hj => hw j (mem_range.mpr (by have := mem_range.mp hj;omega)))
    have hc : ArcGram.total q ∅ {1} z H - H * unweighted q ∅ {1} ≤ (H:ℝ)^2 * 0 := by
      rw [he,sub_self,mul_zero]
    have hp' : 0 ≤ localEnergy q ∅ {1} z δ := sum_nonneg (fun _ _ => nonneg _ _ _)
    have hi := ArcRecover.numeric hp hd h₂ hp' le_rfl ha hb hc
    rw [ArcFlat.count ht,ArcFlat.size] at hi
    linarith only [hi]
  obtain ⟨ha,hb,hp,hw⟩ := ArcLength.scale_choice (N:=N) hd.le
  have h₀ : (0:ℝ) < ArcLength.depth N δ := Nat.cast_pos.mpr ha
  have he := capture ho ∅ {1} hz hw
  rw [ArcFlat.size,exact_total hn hq ho hz hp,ArcFlat.count ht] at he
  have hg : 0 < log N := pos_of_mul_pos_right (by linarith only [hh] : 0 < δ*log N) hd.le
  have hc : 1 ≤ (ArcLength.depth N δ:ℝ)*(3*δ) := by
    apply le_of_mul_le_mul_right _ hg
    linarith only [hb,mul_le_mul_of_nonneg_left hh h₀.le,h₀]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h₀)
  linarith only [he,mul_le_mul_of_nonneg_left hc
    (mul_nonneg h₀.le (Nat.cast_nonneg (α:=ℝ) q.totient))]

theorem population :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q →
      ∀ z : ℂ, ‖z‖ = 1 →
      (N:ℝ)/(160*log N) ≤ (disk q z (ArcBand.width N)).card ∧
      ((disk q z (ArcBand.width N)).card:ℝ) ≤ 6*N/log N := by
  have hg := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ProfileSquares.asymptotics,ArcBand.odd,eventually_ge_atTop 4,
    hg.eventually (eventually_ge_atTop 160)] with N hn ho hN he
  intro q hz hb z hZ
  have hx : (2:ℝ) ≤ sqrt N :=
    (le_sqrt (by norm_num) (Nat.cast_nonneg N)).mpr (by norm_num;exact_mod_cast hN)
  have ht : 2 < q := by exact_mod_cast hx.trans_lt hb.2.1
  have hl := zero_lt_one.trans_le hn.2.1
  have hd : 0 < ArcBand.width N := div_pos (zero_lt_one.trans_le hn.2.2.1) hl
  have hu : ArcBand.width N ≤ 1 :=
    (div_le_one hl).mpr ((Real.log_le_sub_one_of_pos hl).trans (by linarith))
  have hw : ArcBand.width N * log N = log (log N) := div_mul_cancel₀ _ hl.ne'
  have hh := sharp hn.1 hb.2.1 (ho q hb).1 ht hZ hd hu (he.trans_eq hw.symm)
  have hj := OrbitBand.lower hb hn.2.2.1
  have hk := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le q))
    (Real.log_nonneg hn.2.1)).trans hb.2.2.2.2
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh.1 hl.le,hj,
      congrArg (fun a : ℝ => a*q.totient) hw]
  rw [le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right hh.2 hl.le,hk,
    congrArg (fun a : ℝ => a*q.totient) hw]

end
end ArcSize
