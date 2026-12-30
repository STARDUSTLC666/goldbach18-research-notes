import GoldbachRoom

/-!
# Pay for the exceptional endpoints without changing the denominator of the quota
-/

namespace OrientedRepair
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent PartialCover
open scoped Classical
noncomputable section

theorem keep {n a b e δ θ : ℝ} (hn : 0 ≤ n) (ha : n ≤ a+e)
    (he : e ≤ θ*n) (ht : 0 ≤ θ) (hu : θ ≤ 1/8) (hd : δ ≤ θ)
    (hb : (1/2+2*θ)*a ≤ b) : (1/2+δ)*n ≤ b := by
  have h₁ := mul_le_mul_of_nonneg_left (show n-a ≤ θ*n by linarith) (by
    linarith : 0 ≤ 1/2+2*θ)
  have h₂ := mul_le_of_le_one_left (mul_nonneg ht hn) (by linarith : 1/2+2*θ ≤ 1)
  linarith only [h₁,h₂,hb,mul_le_mul_of_nonneg_right hd hn]

theorem preserve {N k : ℕ} {M δ : ℝ} {T D A : Finset ℕ}
    (hh : 0 < ell N) (hm : 1 ≤ M) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ ell N)
    (ht : exactSize N M T) (hne : T.Nonempty) (hl : (T.card:ℝ)^2 ≤ L N)
    (hu : (T.card:ℝ) ≤ M*ell N) (h : frame N T D A)
    (hd : scale N ≤ (D.card:ℝ)) (hr : 8*M*((representations N).card:ℝ) ≤ base N)
    (hδ : ell N*δ ≤ 1/(8*M)*k) : lists k N δ D A := by
  let θ := (k:ℝ)/(8*M*ell N)
  have hp := zero_lt_one.trans_le hm
  have hb : 0 < 8*M*ell N := by positivity
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hθ' : θ ≤ 1/8 := by
    unfold θ
    rw [div_le_iff₀ hb]
    linarith only [hk',le_mul_of_one_le_left hh.le hm]
  have hθδ : δ ≤ θ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hδ
    exact (le_div_iff₀ hb).mpr (by linarith only [hδ])
  have hθk : 4*(T.card:ℝ)*(2*θ) ≤ k := by
    have hh' : θ*(8*M*ell N) = k := div_mul_cancel₀ _ hb.ne'
    linarith only [hh',mul_le_mul_of_nonneg_right hu hθ]
  obtain ⟨_,hd',ha⟩ := exact_hits h
  obtain ⟨P,Q,hp',hq,h₁,h₂,h₃,h₄⟩ :=
    make_lists ht.1 hne hl hd' ha (show 2*θ ≤ 1/4 by linarith) hθk
  have hsub := (high_sub N)
  have he : ((high N).card:ℝ) ≤ θ*D.card := by
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    unfold θ
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    have hkc : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    rw [← base_scale] at hd
    change ell N * base N ≤ _ at hd
    linarith only [mul_le_mul_of_nonneg_right hr hh.le,hd,
      le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) D.card) hkc]
  have hcnt : (D.card:ℝ) ≤ (D \ high N).card + ((high N).card:ℝ) := by
    exact_mod_cast (card_sdiff_add_card_eq_card h.1).symm.le
  have hin : cardinal N P (D \ high N) ≤ cardinal N P D := by
    unfold cardinal TagCover.tagged
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))
  exact ⟨P,Q,hp',hq,h₁,h₂,keep (Nat.cast_nonneg _) hcnt he hθ hθ' hθδ (h₃.trans hin),
    (mul_le_mul_of_nonneg_right (by linarith : 1/2+δ ≤ 1/2+2*θ)
      (Nat.cast_nonneg (α:=ℝ) A.card)).trans h₄⟩

end
end OrientedRepair
