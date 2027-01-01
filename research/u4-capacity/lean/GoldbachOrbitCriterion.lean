import GoldbachOrbitEnergy

/-!
# A single nonnegative second moment of the original tests
-/

namespace OrbitCriterion
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitSquare OrbitBand OrbitEnergy OrbitUniform OrbitSieve MaskCapacity Restorable

def Single : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ q : ℕ, ∃ (_ : NeZero q), band N (log (log N)) q ∧
        unweighted q D A ≤ B * (N:ℝ) * base N

def Every : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), (q.totient:ℝ)*log (log N) ≤ N →
        ∀ w : ℕ → ℂ, (∀ x, ‖w x‖ = 1) → energy q w D A ≤ B * (N:ℝ) * base N

theorem unconditional {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (∃ q : ℕ, band N (log N) q) ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), (q.totient:ℝ)*log N ≤ N →
      unweighted q D A ≤ 146*kappa C * (N:ℝ) * base N := by
  filter_upwards [OrbitBand.find,short hc,ProfileSquares.asymptotics] with N hf h hn
  refine ⟨hf _ hn.2.1 le_rfl,?_⟩
  intro D A hs ht q hz hq
  rw [← standard]
  exact h D A hs ht q hz hq _ fun _ => norm_one

theorem recover {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q →
      ∀ B : ℝ, unweighted q D A ≤ B * (N:ℝ) * base N →
        (D.card:ℝ) ≤ 2*(B+rate C)*scale N := by
  filter_upwards [OrbitEnergy.prime hc,ProfileSquares.asymptotics] with N h hn
  intro D A hs ht q hz hb B hu
  have hi := (abs_le.mp (h D A hs ht q hz hb.1 (fun _ => 1) (fun _ => norm_one))).1
  rw [standard] at hi
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr hn.1
  have hm := OrbitBand.lower hb hn.2.2.1
  apply le_of_mul_le_mul_left _ hp
  rw [← base_scale]
  linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) D.card),
    mul_le_mul_of_nonneg_right hi (Real.log_nonneg hn.2.1),
    mul_le_mul_of_nonneg_right hu (Real.log_nonneg hn.2.1)]

theorem necessary (h : Published) : Every := by
  intro C hc
  obtain ⟨B,H,hB,_,hb⟩ := h C hc
  have := positive hc
  refine ⟨2*B+144*kappa C,by positivity,?_⟩
  filter_upwards [all_moduli hc,ProfileSquares.asymptotics,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)] with N hu hn ht
  intro he D A hs hw q hz hq w h
  have hp := hb N D A he ht hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) hw
  have hv : (D.card:ℝ) ≤ B * scale N := hp.trans_eq (by unfold scale; ring)
  rw [← base_scale] at hv
  have hd : ((OrbitPhase.eligible D q).card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_filter_le _ _)
  have ha : ((OrbitPhase.eligible A q).card:ℝ) ≤ D.card := by
    rw [hs.2.2.1]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  have hg := mul_nonneg hB.le (base_nonneg hn.2.1)
  have hk := (abs_le.mp (hu D A hs hw q hz w h)).2
  have ht' := Nat.cast_nonneg (α:=ℝ) q.totient
  linarith only [hk,mul_le_mul_of_nonneg_left hq hg,
    mul_le_mul_of_nonneg_left (hd.trans hv) ht',mul_le_mul_of_nonneg_left (ha.trans hv) ht']

theorem choose (h : Every) : Single := by
  intro C hc
  obtain ⟨B,hB,hb⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,OrbitBand.fine,ProfileSquares.asymptotics] with N hu hf hn
  intro he D A hs ht
  obtain ⟨q,hq⟩ := hf
  have hz : NeZero q := ⟨hq.1.ne_zero⟩
  have hi : (q.totient:ℝ) * log (log N) ≤ N :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _))
      (Real.log_nonneg hn.2.1)).trans hq.2.2.2.2
  refine ⟨q,hz,hq,?_⟩
  rw [← standard]
  exact hu he D A hs ht q hz hi _ fun _ => norm_one

theorem sufficient (h : Single) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hb⟩ := h C hc
  have := OrbitTarget.rate_pos hc
  refine ⟨2*(B+rate C),by positivity,?_⟩
  filter_upwards [hb,recover hc] with N hu hr
  intro he D A hs ht
  obtain ⟨q,hz,hq,h⟩ := hu he D A hs ht
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (hr D A hs ht q hz hq B h)

theorem exact_single : Published ↔ Single :=
  ⟨fun h => choose (necessary h),sufficient⟩

theorem exact_every : Published ↔ Every :=
  ⟨necessary,fun h => sufficient (choose h)⟩

end
end OrbitCriterion
