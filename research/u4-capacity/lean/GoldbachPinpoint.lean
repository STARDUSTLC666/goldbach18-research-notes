import GoldbachFine

/-!
# Sparse representations force a zero in each prescribed family, or a large swap
-/

namespace Pinpoint
open Finset Filter Real TwistLevels TwistStats PairedBound PairedAsymptotic
  CharacterTransfer SwapAveraging SemiprimeReduction MaskCapacity FineScale
  LaneBound LocalStrip MarkedSwap FixedCapacity
open scoped Classical
noncomputable section

def order (B : ℝ) := 17179869184*B+1

def exactSize (N : ℕ) (M : ℝ) (P : Finset ℕ) :=
  band N (L N) P ∧ P.card = ⌊M*ell N⌋₊

theorem tables {M : ℝ} (hm : 1 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∃ P, exactSize N M P := by
  filter_upwards [TwistLevels.many,grow₂.eventually (eventually_ge_atTop M)] with N h he
  obtain ⟨P,hP,hcard⟩ := h
  have hv : 0 ≤ M*ell N := mul_nonneg (by linarith) (by linarith)
  have hx : (⌊M*ell N⌋₊:ℝ) ≤ P.card := (Nat.floor_le hv).trans (by nlinarith)
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq (Nat.cast_le (α:=ℝ) |>.mp hx)
  exact ⟨Q,fun p h => hP p (hQ h),hq⟩

theorem sizes {N : ℕ} {P : Finset ℕ} {B : ℝ}
    (hb : 0 < B) (he : 1 ≤ ell N) (h : exactSize N (order B) P) :
    0 < P.card ∧ (P.card:ℝ) ≤ order B*ell N ∧ 17179869184*B*ell N < P.card := by
  have ho : 0 < order B := by unfold order; positivity
  have hv : 0 < ell N := zero_lt_one.trans_le he
  have hh : 17179869184*B*ell N < P.card := by
    rw [h.2]
    have h₁ := Nat.lt_floor_add_one (order B*ell N)
    unfold order at *
    linarith
  exact ⟨by exact_mod_cast (show (0:ℝ) < P.card by exact lt_trans (by positivity) hh),
    by rw [h.2]; exact Nat.floor_le (by positivity),hh⟩

theorem overshoot (a : ℕ) {ε B : ℝ} (hε : 0 < ε) (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ allowance N a ε →
      ∀ P, exactSize N (order B) P →
        Cross N a (Focus.scope N P (Focus.depth N (order B))) ∨
          ∃ D A, Shape N D A ∧ Tests (index a ε) N D A ∧ layout N D A ∧
            TagCover.covers N P (D \ representations N) ∧ TagCover.covers N P A ∧
            B*scale N < (D.card:ℝ) := by
  have ho : 1 ≤ order B := by unfold order; linarith
  filter_upwards [FineList.alternative a hε ho,grow₂.eventually (eventually_ge_atTop 1),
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

theorem forced (a : ℕ) {ε : ℝ} (hε : 0 < ε) (h : Capacity (index a ε) layout) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ((representations N).card:ℝ) ≤ allowance N a ε →
      ∀ P, exactSize N M P → Cross N a (Focus.scope N P (Focus.depth N M)) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨order B,by unfold order; linarith,?_⟩
  filter_upwards [overshoot a hε hB,hb] with N h hf
  intro he hr P hp
  refine (h hr P hp).resolve_right ?_
  rintro ⟨D,A,hs,ht,hd,_,_,hu⟩
  exact hu.not_ge (hf he D A hs ht hd)

theorem obstruction (a : ℕ) {ε : ℝ} (hε : 0 < ε) (h : Published) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, Even N →
      ((representations N).card:ℝ) ≤ allowance N a ε →
      (∃ P, exactSize N M P) ∧ ∀ P, exactSize N M P →
        ((Focus.conductors N M P).card:ℝ) ≤ root N * L N^δ ∧
        (∀ q ∈ Focus.conductors N M P, (q:ℝ) ≤ root N*exp (2*ell N*√(M*ell N))) ∧
        Cross N a (Focus.scope N P (Focus.depth N M)) := by
  obtain ⟨M,hM,hh⟩ := forced a hε (of_full h (by unfold index; positivity) layout)
  refine ⟨M,hM,?_⟩
  intro δ hδ
  filter_upwards [tables hM,Focus.short M hδ,Focus.width M,hh,
    grow₂.eventually (eventually_gt_atTop 0)] with N hP hs hw hz he
  intro hev hR
  refine ⟨hP,?_⟩
  intro P hp
  exact ⟨hs P (by rw [hp.2]; exact Nat.floor_le (mul_nonneg (by linarith) he.le)),fun q hq => (hw P hp.1 q hq).1,hz hev hR P hp⟩

theorem abundant (a : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hc : Capacity (index a ε) layout) (h : PsiWindow.PrimitiveLine) :
    ∀ᶠ N : ℕ in atTop, Even N → allowance N a ε < ((representations N).card:ℝ) := by
  obtain ⟨M,hM,hh⟩ := forced a hε hc
  filter_upwards [hh,tables hM] with N hn hp
  intro he
  obtain ⟨P,hP⟩ := hp
  exact lt_of_not_ge fun hr => excludes h _ _ _ (hn he hr P hP)

end
end Pinpoint
