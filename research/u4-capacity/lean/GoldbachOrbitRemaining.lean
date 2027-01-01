import GoldbachOrbitBand

/-!
# An exact prime-modulus criterion using a single choice of phases
-/

namespace OrbitRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitPhase OrbitBand OrbitTwist MaskCapacity Restorable

def One : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ q : ℕ, ∃ (_ : NeZero q), band N (log (log N)) q ∧
        ∃ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) ∧ mixed N q w D A ≤ B * (N:ℝ) * base N

def All : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q →
        ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) → |mixed N q w D A| ≤ B * (N:ℝ) * base N

theorem recover {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q →
        ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) → ∀ B : ℝ,
          mixed N q w D A ≤ B * (N:ℝ) * base N →
          (D.card:ℝ) ≤ 4*(B+error C)*scale N := by
  filter_upwards [OrbitTwist.centered hc,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht q hz hb w hw B hu
  have hi := (abs_le.mp (h D A hs ht q hz hb.2.2.1 w hw)).1
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  have hm := OrbitBand.lower hb hn.2.2.1
  apply le_of_mul_le_mul_left _ hp
  rw [← base_scale]
  linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) D.card),
    mul_le_mul_of_nonneg_right hi (Real.log_nonneg hn.2.1),
    mul_le_mul_of_nonneg_right hu (Real.log_nonneg hn.2.1)]

theorem necessary (h : Published) : All := by
  intro C hc
  obtain ⟨B,H,hB,_,hb⟩ := h C hc
  have := error_pos hc
  refine ⟨B+error C,by positivity,?_⟩
  filter_upwards [OrbitTwist.centered hc,ProfileSquares.asymptotics,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)] with N hu hn ht
  intro he D A hs hw q hz hq w h
  have hp := hb N D A he ht hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) hw
  have hv : (D.card:ℝ) ≤ B * scale N := hp.trans_eq (by unfold scale; ring)
  rw [← base_scale] at hv
  have hj : (q.totient:ℝ) * log (log N) ≤ N :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _))
      (Real.log_nonneg hn.2.1)).trans hq.2.2.2.2
  have hg := mul_nonneg hB.le (base_nonneg hn.2.1)
  have hk := abs_le.mp (hu D A hs hw q hz hq.2.2.1 w h)
  rw [abs_le]
  constructor <;> linarith only [hk,mul_le_mul_of_nonneg_left hj hg,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) q.totient),
    show 0 ≤ (q.totient:ℝ)*D.card by positivity]

theorem choose (h : All) : One := by
  intro C hc
  obtain ⟨B,hB,hb⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,OrbitBand.fine] with N hu hf
  intro he D A hs ht
  obtain ⟨q,hq⟩ := hf
  have hz : NeZero q := ⟨hq.1.ne_zero⟩
  have hw : ∀ _ : ℕ, ‖(1:ℂ)‖ = 1 := fun _ => norm_one
  exact ⟨q,hz,hq,fun _ => 1,hw,(le_abs_self _).trans
    (hu he D A hs ht q hz hq (fun _ => 1) hw)⟩

theorem sufficient (h : One) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hb⟩ := h C hc
  have := error_pos hc
  refine ⟨4*(B+error C),by positivity,?_⟩
  filter_upwards [hb,recover hc] with N hu hr
  intro he D A hs ht
  obtain ⟨q,hz,hq,w,hw,h⟩ := hu he D A hs ht
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (hr D A hs ht q hz hq w hw B h)

theorem exact_one : Published ↔ One :=
  ⟨fun h => choose (necessary h),sufficient⟩

theorem exact_all : Published ↔ All :=
  ⟨necessary,fun h => sufficient (choose h)⟩

end
end OrbitRemaining
