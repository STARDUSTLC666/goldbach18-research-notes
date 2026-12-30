import GoldbachSmoothList

/-!
# The localized obstruction below every fixed power of N
-/

namespace LowZero
open Finset Filter Real TwistLevels TwistStats PairedBound PairedAsymptotic
  CharacterTransfer SwapAveraging SemiprimeReduction MaskCapacity FineScale
  LaneBound MarkedSwap FixedCapacity Pinpoint ListThreshold TagBound
  SmoothTransfer SmoothWindow
open scoped Classical
noncomputable section

theorem overshoot (k : ℕ) {ε B : ℝ} (hε : 0 < ε) (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ target N ε →
      ∀ P, exactSize N (order B) P →
        Far N k (Focus.scope N P (Focus.depth N (order B))) ∨
          ∃ D A, Shape N D A ∧ Tests ε N D A ∧ layout N D A ∧
            TagCover.covers N P (D \ representations N) ∧ TagCover.covers N P A ∧
            B*scale N < (D.card:ℝ) := by
  have ho : 1 ≤ order B := by unfold order; linarith
  filter_upwards [SmoothTransfer.alternative k hε ho,grow₂.eventually (eventually_ge_atTop 1),
    grow.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with N hh he hl hn
  intro hr P hP
  obtain ⟨hp,hps,hgt⟩ := sizes hb he hP
  rcases hh hr P hP.1 hp hps with hz|⟨D,A,hs,ht,hd,hm,ha,hb'⟩
  · exact Or.inl hz
  refine Or.inr ⟨D,A,hs,ht,hd,hm,ha,?_⟩
  have he' := zero_lt_one.trans_le he
  have hpos : 0 < base N := by change 0 < (N:ℝ)*ell N/L N^3; positivity
  rw [← base_scale]
  change B*(ell N*base N) < (D.card:ℝ)
  linarith only [hb',mul_lt_mul_of_pos_right hgt hpos]

theorem forced (k : ℕ) {ε : ℝ} (hε : 0 < ε) (h : Capacity ε layout) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ((representations N).card:ℝ) ≤ target N ε →
      ∀ P, exactSize N M P → Far N k (Focus.scope N P (Focus.depth N M)) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨order B,by unfold order; linarith,?_⟩
  filter_upwards [overshoot k hε hB,hb] with N h hf
  intro he hr P hp
  refine (h hr P hp).resolve_right ?_
  rintro ⟨D,A,hs,ht,hd,_,_,hu⟩
  exact hu.not_ge (hf he D A hs ht hd)

theorem obstruction (k : ℕ) {ε : ℝ} (hε : 0 < ε) (h : Published) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      ((representations N).card:ℝ) ≤ target N ε →
      (∃ P, exactSize N M P) ∧ ∀ P, exactSize N M P →
        ((Focus.conductors N M P).card:ℝ) ≤ root N * L N^δ ∧
        (∀ q ∈ Focus.conductors N M P, (q:ℝ) ≤ root N*exp (2*ell N*√(M*ell N))) ∧
        Far N k (Focus.scope N P (Focus.depth N M)) := by
  obtain ⟨M,hM,hh⟩ := forced k hε (of_full h hε.le layout)
  refine ⟨M,hM,?_⟩
  intro δ hδ
  filter_upwards [tables hM,Focus.short M hδ,Focus.width M,hh,
    grow₂.eventually (eventually_gt_atTop 0)] with N hP hs hw hz he
  intro hev hR
  refine ⟨hP,?_⟩
  intro P hp
  exact ⟨hs P (by rw [hp.2]; exact Nat.floor_le (mul_nonneg (by linarith) he.le)),fun q hq => (hw P hp.1 q hq).1,hz hev hR P hp⟩

theorem abundant (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hc : Capacity ε layout) (h : PsiWindow.PrimitiveLine) :
    ∀ᶠ N : ℕ in atTop, Even N → target N ε < ((representations N).card:ℝ) := by
  obtain ⟨M,hM,hh⟩ := forced k hε hc
  filter_upwards [hh,tables hM] with N hn hp
  intro he
  obtain ⟨P,hP⟩ := hp
  exact lt_of_not_ge fun hr => SmoothWindow.excludes h _ _ _ (hn he hr P hP)

end
end LowZero
