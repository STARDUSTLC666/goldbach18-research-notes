import GoldbachLowZero

/-!
# Restricted capacity and asymptotic Goldbach at every positive exponent
-/

namespace AllPositive
open Finset Filter Real TwistLevels TwistStats PairedBound PairedAsymptotic
  CharacterTransfer SwapAveraging SemiprimeReduction MaskCapacity FineScale
  LaneBound MarkedSwap FixedCapacity Pinpoint ListThreshold TagBound
  SmoothTransfer SmoothWindow
open scoped Classical
noncomputable section

theorem sufficient {ε : ℝ} (hε : 0 < ε) {P : ℕ → Finset ℕ} (hp : legal P) (hk : thin P) :
    Capacity ε (ListThreshold.family P) := by
  obtain ⟨K,hK,h⟩ := hk
  have hc : (0:ℝ) ≤ ε := by positivity
  refine ⟨K*priceTag ε,mul_pos hK (positive hc),?_⟩
  filter_upwards [TagCover.sharp hc,hp,h] with N hh hP ht
  intro he D A hs ha hf
  exact hh he (P N) hP K (ht he (blocked hs hf.1)) D A hs ha (Or.inr hf.2.2)

theorem localized (k : ℕ) {ε : ℝ} (hε : 0 < ε) {P} (hp : legal P)
    (h : Capacity ε (ListThreshold.family P)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      ∀ Q ⊆ P N, exactSize N M Q → Far N k (Focus.scope N Q (Focus.depth N M)) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨order B,by unfold order; linarith,?_⟩
  filter_upwards [LowZero.overshoot k hε hB,hb,hp,grow.eventually (eventually_gt_atTop 0)]
    with N ho hc _ hl
  intro he hn Q hQ hq
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hn)
  have hr : ((representations N).card:ℝ) ≤ target N ε := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold target root
    positivity
  refine (ho hr Q hq).resolve_right ?_
  rintro ⟨D,A,hs,ht,hd,hd',ha,hgt⟩
  rw [hem,sdiff_empty] at hd'
  have hf : both N (P N) D A := enlarge hQ ⟨forget_pairs hn hd,hd',ha⟩
  exact hgt.not_ge (hc he D A hs ht hf)

theorem exact_threshold {ε : ℝ} (hε : 0 < ε) {P} (hp : legal P)
    (hz : PsiWindow.PrimitiveLine) :
    Capacity ε (ListThreshold.family P) ↔ thin P := by
  refine ⟨?_,AllPositive.sufficient hε hp⟩
  intro h
  obtain ⟨M,hM,hh⟩ := localized 1 hε hp h
  have hM' := zero_lt_one.trans_le hM
  refine ⟨M,hM',?_⟩
  filter_upwards [hh,hp,grow₂.eventually (eventually_gt_atTop 0)] with N hn hP he
  intro hev hm
  by_contra! hgt
  obtain ⟨Q,hQ,hq⟩ := NearTwo.subtable hP hM' he hgt
  exact SmoothWindow.excludes hz _ _ _ (hn hev hm Q hQ hq)

theorem above {ε : ℝ} (hε : 0 < ε) {P : ℕ → Finset ℕ} (hp : legal P)
    (hg : ∀ K : ℝ, 0 < K → ∀ᶠ N : ℕ in atTop, K*ell N < (P N).card)
    (hz : PsiWindow.PrimitiveLine) :
    Capacity ε (ListThreshold.family P) ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  rw [exact_threshold hε hp hz]
  constructor
  · rintro ⟨K,hK,h⟩
    filter_upwards [h,hg K hK] with N hn hN
    exact fun he => by_contradiction (fun hm => hN.not_ge (hn he hm))
  intro h
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [h] with N hn
  exact fun he hm => (hm (hn he)).elim

theorem equivalence {ε : ℝ} (hε : 0 < ε) (hz : PsiWindow.PrimitiveLine) :
    Capacity ε pureBox ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  constructor
  · rintro ⟨B,hB,hb⟩
    have hM : 1 ≤ order B := by unfold order; linarith
    filter_upwards [LowZero.overshoot 1 hε hB,hb,tables hM,grow.eventually (eventually_gt_atTop 0)]
      with N ho hu hp hl
    intro he
    by_contra hn
    have hem : representations N = ∅ :=
      not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hn)
    obtain ⟨P,hP⟩ := hp
    have hr : ((representations N).card:ℝ) ≤ target N ε := by
      rw [hem,card_empty,Nat.cast_zero]
      unfold target root
      positivity
    obtain ⟨D,A,hs,ht,hd,_,_,hgt⟩ := (ho hr P hP).resolve_left (SmoothWindow.excludes hz _ _ _)
    exact hgt.not_ge (hu he D A hs ht (forget_pairs hn hd))
  intro h
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h] with N hn
  intro he D A hs _ hh
  exact (blocked hs hh (hn he)).elim

end
end AllPositive
