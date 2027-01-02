import GoldbachPrismReturn

/-!
# A joint second moment for the complete D and A, at all squarefree levels

Here power sums the squares of unnormalized character sums. No prime or
composite is discarded in the conclusion.
-/

namespace PrismMoment
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrismScale PrismSpectrum PrismBound ProfileDivisors

def factor (C : ℝ) := 32*PrismBound.coeff C+8
def joint (N : ℕ) (D A : Finset ℕ) :=
  PrismSpectrum.power D (horizon N) + PrismSpectrum.power A (horizon N)

variable {C : ℝ} {N : ℕ} {D A S : Finset ℕ}

theorem positive (hc : 0 ≤ C) : 1 ≤ factor C := by
  unfold factor PrismBound.coeff PrismScale.price
  linarith

theorem price (hc : 0 ≤ C) : ∀ᶠ N : ℕ in atTop,
    (cutoff N:ℝ)^2 * (tolerance C N)^2 ≤ FanScale.V N * scale N := by
  filter_upwards [PrismScale.ready hc,CommonRows.payment hc] with N h hh
  have hx := hh 1 le_rfl (one_le_pow₀ h.pos)
  have hl := zero_lt_one.trans_le h.log1
  have hn := h.nat
  have hu := h.twice
  have ht : 0 ≤ tolerance C N := by unfold tolerance;positivity
  have he : (cutoff N:ℝ)*tolerance C N ≤ CommonErrors.rate N := by
    rw [Nat.cast_one,div_one] at hx
    rw [cutoff,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans hx
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) he 2).trans ?_
  unfold CommonErrors.rate FanScale.V FanScale.J scale
  field_simp
  nlinarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=3) hu) h.log1]

theorem one (hc : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A →
    scale N ≤ D.card → ∀ S : Finset ℕ, S = D ∨ S = A →
    PrismSpectrum.power S (horizon N) ≤ factor C * FanScale.V N * D.card := by
  filter_upwards [PrismScale.ready hc,core_loss hc,price hc] with N h he hp
  intro D A hs ht hk S hS
  have hv := PrismBound.deleted hc h hs ht (he _ _ hs ht) hk
  have hh := PrismReturn.transfer hc h hs ht hS
  rw [PrismSpectrum.energy (PrismReturn.reach h) (clean_prime hs)] at hh
  have hV : 0 ≤ FanScale.V N :=
    mul_nonneg (zero_le_one.trans h.twice) (FanScale.positive h.nat h.log1).le
  unfold factor
  linarith only [hv,hh,hp.trans (mul_le_mul_of_nonneg_left hk hV)]

theorem simultaneous (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A → scale N ≤ D.card →
      joint N D A ≤ 2*factor C * FanScale.V N * D.card := by
  filter_upwards [one hc] with N h
  intro D A hs ht hk
  unfold joint
  linarith only [h D A hs ht hk D (Or.inl rfl),h D A hs ht hk A (Or.inr rfl)]

def biased (N : ℕ) (D A : Finset ℕ) :=
  (D.card:ℝ)^2 * log N ≤ joint N D A * log (log N)

theorem hit (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A → biased N D A →
      (D.card:ℝ) ≤ 2*factor C * scale N := by
  filter_upwards [simultaneous hc, PrismScale.ready hc] with N h hn
  intro D A hs ht hb
  rcases le_total (D.card:ℝ) (scale N) with hsmall|hk
  · exact hsmall.trans (le_mul_of_one_le_left hn.signs.2.2.le (by linarith only [positive hc]))
  have hp := hn.signs.2.2.trans_le hk
  have hl := zero_lt_one.trans_le hn.log1
  have hu := zero_le_one.trans hn.twice
  have he : FanScale.V N * log (log N) = scale N * log N := by
    unfold FanScale.V FanScale.J scale
    field_simp
  apply le_of_mul_le_mul_right _ (mul_pos hp hl)
  unfold biased at hb
  linarith only [hb,mul_le_mul_of_nonneg_right (h D A hs ht hk) hu,
    congrArg (fun x : ℝ => 2*factor C*D.card*x) he]

def residual : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A, Shape N D A → Tests C N D A → ¬biased N D A → (D.card:ℝ) ≤ B*scale N

theorem equivalent : Published ↔ residual := by
  constructor
  · intro h C hc
    obtain ⟨B,H,hB,_,hu⟩ := h C hc
    refine ⟨B,hB,?_⟩
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)]
      with N hn
    intro he D A hs ht _
    exact (hu N D A he hn hs.1 hs.2.1 hs.2.2.1
      ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht).trans_eq (by unfold scale;ring)
  intro h
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hu⟩ := h C hc
  refine ⟨max B (2*factor C),lt_max_of_lt_left hB,?_⟩
  filter_upwards [hu,hit hc,PrismScale.ready hc] with N hbound hb hn
  intro he D A hs ht
  refine (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ?_
  by_cases hx : biased N D A
  · exact (hb D A hs ht hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn.signs.2.2.le)
  exact (hbound he D A hs ht hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn.signs.2.2.le)

end
end PrismMoment
