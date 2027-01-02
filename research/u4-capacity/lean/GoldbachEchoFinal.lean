import GoldbachEchoSieve
import GoldbachEchoTally
import GoldbachEchoModel

/-!
# An equivalent estimate on sparse nonzero shifts in the low moment case
-/

namespace EchoFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoShape EchoOffsets EchoSpread EchoBand EchoCritical EchoTally

def estimate : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A, Shape N D A → Tests C N D A → ¬PrismMoment.biased N D A →
      log N * total N D A ≤ B*scale N * volume N

theorem positive {N : ℕ} (h : Ready N) : 0 < volume N := by
  have hn := h.nat
  have hl := h.hl
  exact lt_of_lt_of_le (by positivity) h.many

theorem equivalent : Published ↔ estimate := by
  rw [PrismMoment.equivalent]
  constructor
  · intro h C hc
    obtain ⟨B,hB,hu⟩ := h C hc
    refine ⟨96*B,by positivity,?_⟩
    filter_upwards [hu,EchoBand.ready,not_many] with N hv hn hi
    intro he D A hs ht hb
    refine (EchoTally.upper hn hi hs).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (hv he D A hs ht hb) (positive hn).le) (by norm_num : (0:ℝ) ≤ 96)).trans_eq (by ring)
  intro h C hc
  obtain ⟨B,hB,hu⟩ := h C hc
  refine ⟨max 4096 (32*B),lt_max_of_lt_left (by norm_num),?_⟩
  filter_upwards [hu,EchoBand.ready] with N hv hn
  intro he D A hs ht hb
  have hf : 0 ≤ scale N := by have := hn.hl;unfold scale;positivity
  rcases le_or_gt (D.card:ℝ) (4096*scale N) with hk|hk
  · exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hf)
  apply le_of_mul_le_mul_right _ (positive hn)
  linarith only [EchoTally.lower hn hs hk,hv he D A hs ht hb]

theorem extensive {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A →
      4096*scale N < D.card →
      (D.card:ℝ)*N ≤ 128*EchoSieve.limit C*scale N*log N^2*(popular N D A).card := by
  filter_upwards [EchoBand.ready,EchoSieve.uniform hc] with N hn h
  intro D A hs ht hk
  have hl := hn.hl
  have hx := sum_le_sum fun y hy => (h D A hs ht hk y hy).2.2
  rw [sum_const,nsmul_eq_mul] at hx
  change total N D A ≤ _ at hx
  have hu := (mul_le_mul_of_nonneg_left hn.many (Nat.cast_nonneg (α:=ℝ) D.card)).trans
    (EchoTally.lower hn hs hk)
  have hv := hu.trans (mul_le_mul_of_nonneg_left hx (by positivity))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hv
  linarith only [hv]

theorem few {C B : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A →
      log N^2 * (popular N D A).card ≤ B*N →
      (D.card:ℝ) ≤ max 4096 (128*EchoSieve.limit C*B) * scale N := by
  filter_upwards [EchoBand.ready,extensive hc] with N hn h
  intro D A hs ht hb
  have hf : 0 ≤ scale N := by have := hn.hl;unfold scale;positivity
  rcases le_or_gt (D.card:ℝ) (4096*scale N) with hk|hk
  · exact hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hf)
  have hp : 0 ≤ EchoSieve.limit C := by unfold EchoSieve.limit FreeMain.coeff;positivity
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn.nat : 0 < (N:ℝ))
  linarith only [h D A hs ht hk,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 128*EchoSieve.limit C*scale N by positivity)]

end
end EchoFinal
