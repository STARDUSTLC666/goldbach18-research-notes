import GoldbachDrift

/-!
# A restricted capacity criterion with a test exponent tending to zero
-/

namespace MovingExponent
open Finset Filter Real TwistLevels TwistStats PairedBound PairedAsymptotic
  CharacterTransfer SwapAveraging SemiprimeReduction MaskCapacity FineScale
  LaneBound MarkedSwap FixedCapacity Pinpoint ListThreshold TagBound
  SmoothTransfer SmoothWindow TwistBoost RoundTests
open scoped Classical
noncomputable section

theorem overshoot (k : ℕ) {C : ℕ → ℝ} {B : ℝ} (hg : grows C) (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ H (order B) N →
      ∀ P, exactSize N (order B) P →
        Far N k (Focus.scope N P (Focus.depth N (order B))) ∨
          ∃ D A, Shape N D A ∧ Tests (C N) N D A ∧ layout N D A ∧
            TagCover.covers N P (D \ representations N) ∧ TagCover.covers N P A ∧
            B*scale N < (D.card:ℝ) := by
  have ho : 1 ≤ order B := by unfold order; linarith
  filter_upwards [SmoothTransfer.variable_tests k ho (H (order B)) C (size _ hg) (budget ho),grow₂.eventually (eventually_ge_atTop 1),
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


def claim (C : ℕ → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A →
    Tests (C N) N D A → pureBox N D A → (D.card:ℝ) ≤ B*scale N

theorem obstruction {C : ℕ → ℝ} (hg : grows C) (h : claim C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      (∃ P, exactSize N M P) ∧ ∀ P, exactSize N M P →
        Far N k (Focus.scope N P (Focus.depth N M)) := by
  obtain ⟨B,hB,hb⟩ := h
  have hM : 1 ≤ order B := by unfold order; linarith
  refine ⟨order B,hM,?_⟩
  intro k
  filter_upwards [overshoot k hg hB,hb,tables hM] with N ho hu hp
  intro he hn
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hn)
  have hr : ((representations N).card:ℝ) ≤ H (order B) N := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold H root
    positivity
  refine ⟨hp,fun P hP => (ho hr P hP).resolve_right ?_⟩
  rintro ⟨D,A,hs,ht,hd,_,_,hgt⟩
  exact hgt.not_ge (hu he D A hs ht (forget_pairs hn hd))

theorem equivalence {C : ℕ → ℝ} (hg : grows C) (hz : PsiWindow.PrimitiveLine) :
    claim C ↔ ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  constructor
  · intro h
    obtain ⟨M,_,hh⟩ := obstruction hg h
    filter_upwards [hh 1] with N hn
    intro he
    by_contra hr
    obtain ⟨⟨P,hP⟩,hf⟩ := hn he hr
    exact SmoothWindow.excludes hz _ _ _ (hf P hP)
  intro h
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h] with N hn
  intro he D A hs _ hh
  exact (blocked hs hh (hn he)).elim

def exampleExponent (N : ℕ) := (√(√(ell N)))⁻¹

theorem tends_zero : Tendsto exampleExponent atTop (nhds 0) :=
  (Real.tendsto_sqrt_atTop.comp roots).inv_tendsto_atTop

theorem example_grows : grows exampleExponent := by
  apply (Real.tendsto_sqrt_atTop.comp roots).congr'
  filter_upwards [grow₂.eventually (eventually_gt_atTop 0)] with N he
  change √(√(ell N)) = (√(√(ell N)))⁻¹ * √(ell N)
  have h := mul_self_sqrt (sqrt_nonneg (ell N))
  generalize √(ell N) = x at h ⊢
  by_cases hx : √x = 0
  · simp [hx]
  field_simp
  exact (sq _).trans h

theorem example_iff (hz : PsiWindow.PrimitiveLine) :
    claim exampleExponent ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N :=
  equivalence example_grows hz

end
end MovingExponent
