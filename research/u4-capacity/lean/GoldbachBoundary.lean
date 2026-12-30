import GoldbachAbove

/-!
# What would be needed to push below the scale of the overlap budget

The zero alternative is unconditional. Excluding the zero requires a
separate hypothesis about primitive nonprincipal characters.
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent
open scoped Classical
noncomputable section

theorem affordable {N k : ℕ} {M δ : ℝ} {T : Finset ℕ}
    (hm : 1 ≤ M) (he : 0 < ell N) (hk : (k:ℝ) ≤ ell N)
    (ht : (T.card:ℝ) ≤ M*ell N) (h : ell N*δ ≤ 1/(4*M)*k) :
    δ ≤ 1/4 ∧ 4*(T.card:ℝ)*δ ≤ k := by
  by_cases hδ : δ ≤ 0
  · exact ⟨by linarith,(mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ).trans
      (Nat.cast_nonneg _)⟩
  have hm' := zero_lt_one.trans_le hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  constructor
  · apply le_of_mul_le_mul_left _ he
    linarith only [h,hk,mul_le_mul_of_nonneg_right hm (mul_nonneg he.le (not_le.mp hδ).le)]
  linarith only [h,mul_le_mul_of_nonneg_right ht (not_le.mp hδ).le]

theorem obstruction {C : ℕ → ℝ} {k : ℕ → ℕ} {δ : ℕ → ℝ}
    (hg : grows C) (hk : allowed k) (h : capacity C k δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j : ℕ, ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      ell N*δ N ≤ 1/(4*M)*k N →
      (∃ T, exactSize N M T) ∧ ∀ T, exactSize N M T →
        Far N j (Focus.scope N T (Focus.depth N M)) := by
  obtain ⟨B,hB,hb⟩ := h
  have hM : 1 ≤ Pinpoint.order B := by unfold Pinpoint.order; linarith
  refine ⟨Pinpoint.order B,hM,?_⟩
  intro j
  filter_upwards [MovingExponent.overshoot j hg hB,hb,tables hM,short_tables hM,
    hk,grow₂.eventually (eventually_gt_atTop 0)] with N ho hu hp ht' hkn he'
  intro he hn hδ
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hn)
  have hr : ((representations N).card:ℝ) ≤ MovingExponent.H (Pinpoint.order B) N := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold MovingExponent.H root
    positivity
  refine ⟨hp,fun T hT => (ho hr T hT).resolve_right ?_⟩
  rintro ⟨D,A,hs,ht,hd,hD,hA,hgt⟩
  rw [hem,sdiff_empty] at hD
  obtain ⟨hne,hl,htc⟩ := ht' T hT
  obtain ⟨h₁,h₂⟩ := affordable hM he' hkn.2 htc hδ
  exact hgt.not_ge (hu he D A hs ht (forget_pairs hn hd)
    (make_lists hT.1 hne hl hD hA h₁ h₂))

theorem necessary {C : ℕ → ℝ} {k : ℕ → ℕ} {δ : ℕ → ℝ}
    (hg : grows C) (hk : allowed k) (hz : PsiWindow.PrimitiveLine)
    (h : capacity C k δ) : separated k δ := by
  obtain ⟨M,hm,hh⟩ := obstruction hg hk h
  have hm' := zero_lt_one.trans_le hm
  refine ⟨1/(4*M),by positivity,?_⟩
  filter_upwards [hh 1] with N hn
  intro he hu
  by_contra! hf
  obtain ⟨⟨T,hT⟩,hx⟩ := hn he hu hf.le
  exact SmoothWindow.excludes hz _ _ _ (hx T hT)

theorem exact_threshold {C : ℕ → ℝ} {k : ℕ → ℕ} {δ : ℕ → ℝ}
    (hg : grows C) {c : ℝ} (hc : 0 ≤ c) (hu : ∀ᶠ N in atTop, C N ≤ c)
    (hk : allowed k) (hz : PsiWindow.PrimitiveLine) :
    capacity C k δ ↔ separated k δ :=
  ⟨necessary hg hk hz,sufficient hc hu hk⟩

end
end PartialCover
