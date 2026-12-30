import GoldbachBuffer

/-!
# The representation allowance can approach the entire test tolerance
-/

namespace OrientedRepair
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent PartialCover
open scoped Classical
noncomputable section

theorem oversize {B : ℝ} {N : ℕ} {P : Finset ℕ} (hb : 0 < B)
    (he : 1 ≤ ell N) (hl : 0 < L N) (hn : 0 < N)
    (hP : exactSize N (Pinpoint.order B) P) {D : Finset ℕ}
    (h : P.card*base N ≤ 17179869184*D.card) :
    B*scale N < (D.card:ℝ) := by
  have hgt := (sizes hb he hP).2.2
  have he' := zero_lt_one.trans_le he
  have hpos : 0 < base N := by change 0 < (N:ℝ)*ell N/L N^3; positivity
  rw [← base_scale]
  change B*(ell N*base N) < (D.card:ℝ)
  linarith only [h,mul_lt_mul_of_pos_right hgt hpos]

theorem alternative {C : ℕ → ℝ} {k : ℕ → ℕ} {c : ℝ}
    (hg : grows C) (hu : ∀ᶠ N in atTop, C N ≤ c) (hk : allowed k)
    (j : ℕ) {B : ℝ} (hb : 1 ≤ B) {η : ℝ} (hη : 0 < η) :
    let M := Pinpoint.order B
    ∀ᶠ N : ℕ in atTop, (∃ T, exactSize N M T) ∧
      ∀ δ : ℝ, ell N*δ ≤ 1/(8*M)*k N →
      ((representations N).card:ℝ) ≤ (1-η)*tolerance (C N) N →
      ∀ T, exactSize N M T →
        Far N j (Focus.scope N T (Focus.depth N M)) ∨
        ∃ D A, Shape N D A ∧ Tests (C N) N D A ∧ frame N T D A ∧
          lists (k N) N δ D A ∧ B*scale N < (D.card:ℝ) := by
  intro M
  have hb' := zero_lt_one.trans_le hb
  have hm : 1 ≤ M := by unfold M Pinpoint.order; linarith
  have hm' := zero_lt_one.trans_le hm
  have cost : ∀ᶠ N : ℕ in atTop, root N/100 ≤ MovingExponent.H M N ∧
      6*8589934592*tolerance (C N) N ≤ base N := by
    filter_upwards [MovingExponent.size M hg,room hu (by norm_num : (0:ℝ) ≤ 6*8589934592)]
      with N hr hs
    exact ⟨hr.1,hs⟩
  filter_upwards [variable_tests j hm (MovingExponent.H M) C cost (MovingExponent.budget hm),
    room hu (by positivity : 0 ≤ 8*M),savings hg M hη,tables hm,short_tables hm,hk,
    grow₂.eventually (eventually_ge_atTop 1),grow.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with N ha hr hs ht hs' hk' he hl hn
  refine ⟨ht,?_⟩
  intro δ hd hR T hT
  obtain ⟨hne,hl',hu'⟩ := hs' T hT
  rcases ha (by linarith only [hR,hs]) T hT.1 (card_pos.mpr hne) hu' with hz|⟨D,A,hd',ht',hf,hb''⟩
  · exact Or.inl hz
  have hgt := oversize hb' he (zero_lt_one.trans_le hl) hn hT hb''
  have hscale : 0 ≤ scale N := by
    rw [← base_scale]
    exact mul_nonneg (zero_le_one.trans he) (base_nonneg hl)
  have h₁ := (le_mul_of_one_le_left hscale hb).trans hgt.le
  have h₂ : 0 ≤ tolerance (C N) N := by
    change 0 ≤ root N*L N^C N
    exact mul_nonneg (sqrt_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hl) _)
  have h₃ : 8*M*((representations N).card:ℝ) ≤ base N :=
    (mul_le_mul_of_nonneg_left (hR.trans (mul_le_of_le_one_left h₂ (by linarith)))
      (by positivity)).trans hr
  exact Or.inr ⟨D,A,hd',ht',hf,preserve (zero_lt_one.trans_le he) hm hk'.1 hk'.2
    hT hne hl' hu' hf h₁ h₃ hd,hgt⟩

end
end OrientedRepair
