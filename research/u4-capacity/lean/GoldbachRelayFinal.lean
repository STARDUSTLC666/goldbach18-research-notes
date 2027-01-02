import GoldbachRelayRate

/-!
# The original U4 claim is unchanged by an existential restriction on tests

A common family is chosen before the swap. The transfer conclusion is about
attainable cardinalities, not about validity of the same input under every test.
-/

namespace RelayFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

open RelayGate RelayBody RelayRate

def small (N : ℕ) (I : Finset (ℕ → ℂ)) :=
  basic N ⊆ I ∧ I ⊆ bank N ∧ (I.card:ℝ) ≤ width N

def Sparse : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∃ I, small N I ∧ ∀ D A, Shape N D A → Passes I (tolerance C N) D A →
      (D.card:ℝ) ≤ B*scale N

theorem dominates : ∀ᶠ N : ℕ in atTop, 4*sqrt N ≤ width N := by
  filter_upwards [ProfileSquares.asymptotics,RareCut.slow 4 4] with N hn h
  have hw := zero_lt_one.trans_le hn.2.1
  have hp := one_le_pow₀ (n:=3) hn.2.2.1
  rw [width,le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_right h (sqrt_nonneg (N:ℝ))
  rw [mul_self_sqrt (Nat.cast_nonneg _)] at hh
  exact (by linarith only [hh] : 4*sqrt N*log N^4 ≤ (N:ℝ)).trans
    (le_mul_of_one_le_right (by positivity) hp)

theorem little (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, width N ≤ δ*scale N := by
  filter_upwards [ProfileSquares.asymptotics,TwistLevels.logpower 1 (1/δ)] with N hn h
  have hl := zero_lt_one.trans_le hn.2.1
  have hp : 0 ≤ scale N := by unfold scale;positivity
  rw [RelayRate.identity hn.2.1]
  apply mul_le_mul_of_nonneg_right _ hp
  rw [FanBudget.rate,div_le_iff₀ hl]
  change 1/δ*log (log N)^1 ≤ log N at h
  rw [pow_one,div_mul_eq_mul_div,one_mul,div_le_iff₀ hd,mul_comm (log N)] at h
  exact h

theorem sparse_transfer {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∃ I, small N I ∧
      ∀ D A, Shape N D A → Passes I (tolerance C N) D A →
        ∃ D' A', Shape N D' A' ∧ D.card ≤ D'.card ∧ Tests (C+1) N D' A' := by
  let ε := 2*(16*RelayRate.factor C+11)
  have hp : 0 < 16*RelayRate.factor C+11 := by unfold RelayRate.factor;positivity
  have he : 0 < ε := by unfold ε;positivity
  have ha : param C ε = 1/2 := by
    change (16*RelayRate.factor C+11)/(2*(16*RelayRate.factor C+11)) = 1/2
    field_simp
  filter_upwards [RelayRate.main hc he,dominates,ProfileSquares.asymptotics,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (1+ε))] with N hx hw hn hL
  obtain ⟨I,hi,ht⟩ := hx
  have hs : 1 ≤ sqrt (N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn.1)
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (RelayGate.size hi)
  rw [ha,Nat.cast_add,RelayRate.length] at h₁
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ ((1:ℝ)/2)^2 * width N from
    mul_nonneg (sq_nonneg _) (by linarith only [hs,hw]))
  have h₃ := Nat.floor_le (sqrt_nonneg (N:ℝ))
  refine ⟨I,⟨hi.1,hi.2.1,by linarith only [hs,hw,h₁,h₂,h₃]⟩,?_⟩
  intro D A hshape htests
  have hl := zero_lt_one.trans_le hn.2.1
  change 1+ε ≤ log N at hL
  have hadd : tolerance C N + ε*sqrt N ≤ tolerance (C+1) N := by
    have hz := Real.one_le_rpow hn.2.1 hc
    unfold tolerance
    rw [Real.rpow_add_one hl.ne',mul_comm ε,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hL (zero_le_one.trans hz),
      mul_le_mul_of_nonneg_right hz he.le]
  obtain ⟨D',A',hh,hk,hz⟩ := monotone (ht D A hshape htests) hadd
  exact ⟨D',A',hh,hk,RelayGate.full.mp hz⟩

theorem equivalent : Published ↔ Sparse := by
  constructor
  · intro h C hc
    obtain ⟨B,H,hB,_,hu⟩ := h (C+1) (by positivity)
    refine ⟨B,hB,?_⟩
    filter_upwards [sparse_transfer hc,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)] with N hs hn
    intro he
    obtain ⟨I,hi,ht⟩ := hs
    refine ⟨I,hi,?_⟩
    intro D A hv hw
    obtain ⟨D',A',hh,hk,hz⟩ := ht D A hv hw
    have hbound := hu N D' A' he hn hh.1 hh.2.1 hh.2.2.1
      ((PrimitiveTests.shape_pair N D' A').mpr hh.2.2.2) hz
    exact (Nat.cast_le.mpr hk).trans (hbound.trans_eq (by unfold scale;ring))
  intro h
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hu⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hu] with N hn
  intro he D A hs ht
  obtain ⟨I,hi,h⟩ := hn he
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
    (h D A hs (fun z hz => RelayGate.full.mpr ht z (hi.2.1 hz)))

end
end RelayFinal
