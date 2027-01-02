import GoldbachBeaconWitness

/-!
# A genuine separation on even numbers with enough prime representations
-/

namespace BeaconNormal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconWitness BeaconBound BeaconLevels FanFactor FanScale CensusReserve CensusRows

def clear (C : ℝ) (a N : ℕ) : Prop :=
  (∃ k : ℕ, V N ≤ (k:ℝ) ∧ possible C N k) ∧
  tolerance C N < threshold a N ∧
  ∀ D A, Shape N D A → Principal C N D A → detectable a N D A

def rich (N : ℕ) := (N:ℝ)/512 < ((representations N).card:ℝ) * (log N)^2

variable {C M : ℝ} {N a : ℕ}

theorem room (hc : 0 ≤ C) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, Even N → BeaconBound.ratio N ≤ M →
      ∃ k : ℕ, V N ≤ (k:ℝ) ∧ possible C N k := by
  filter_upwards [CensusReserve.common hc,CensusAsymptotic.lower hc (by linarith : 2 < 4*(C+1)),
    CensusCost.small_error (CensusAvoid.penalty C),ProfileSquares.asymptotics,
    UniformPairs.representation_upper,FanScale.logs.eventually (eventually_ge_atTop (85000*M))]
    with N hs hb hx hn hu hl
  intro he hr
  obtain ⟨U,hU⟩ := hs he
  have hp := (FanScale.positive hn.1 hn.2.1).le
  have hv : J N ≤ V N := le_mul_of_one_le_left hp hn.2.2.1
  have hk : V N ≤ U.card := by linarith only [hx,hb,hU.2.2.2,hv,hp]
  have h₁ := hu N (mem_Icc.mpr ⟨hn.1,by omega⟩) he
  change 85000*M ≤ log (log N) at hl
  have h₂ : ((representations N).card:ℝ) ≤ (85000*M)*J N := by
    rw [J,← mul_div_assoc,le_div_iff₀ (pow_pos (zero_lt_one.trans_le hn.2.1) 2)]
    change EulerBounds.E N.primeFactors ≤ M at hr
    linarith only [h₁,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) N)]
  have ht : (CensusPairs.forced N).card ≤ U.card := by
    refine le_trans (card_le_card (show CensusPairs.forced N ⊆ representations N from
      filter_subset _ _)) (Nat.cast_le (α:=ℝ) |>.mp ?_)
    exact h₂.trans ((mul_le_mul_of_nonneg_right hl hp).trans hk)
  exact ⟨U.card,hk,(interval hc hn.2.1 hU le_rfl).mpr ht⟩

theorem principal_only {D A : Finset ℕ} (ht : Tests C N D A) : Principal C N D A := by
  intro q hq hb
  have : NeZero q := ⟨hq.ne'⟩
  exact ht q 1 hb

theorem excludes (h : clear C a N) : ¬PairFrequency.admissible C N := by
  rintro ⟨_,D,A,hs,ht⟩
  obtain ⟨q,hq,_,_,_,hu,_,χ,_,hx⟩ := h.2.2 D A hs (principal_only ht)
  have : NeZero q := ⟨hq.ne'⟩
  exact hx.not_ge ((ht q χ hu).trans h.2.1.le)

theorem sufficient (hc : 0 ≤ C) (M : ℝ) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ N : ℕ in atTop, Even N → BeaconBound.ratio N ≤ M →
      rich N → clear C a N := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max 1 (512*BeaconWitness.factor C*M))
  have ha' : 1 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  refine ⟨a,ha',?_⟩
  filter_upwards [room hc M,detect hc ha',ProfileSquares.asymptotics] with N h hd hn
  intro he hr hu
  refine ⟨h he hr,hd he ?_⟩
  rw [J,← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans_le hn.2.1) 2)]
  have hp : 0 < BeaconWitness.factor C := by unfold BeaconWitness.factor;have := BeaconBound.basic hc;positivity
  have h₁ := mul_le_mul_of_nonneg_left hr hp.le
  have h₂ : 512*BeaconWitness.factor C*M < a := lt_of_le_of_lt (le_max_right _ _) ha
  have h₃ := mul_lt_mul_of_pos_left (show (N:ℝ)/512 < ((representations N).card:ℝ) * (log N)^2 from hu) (Nat.cast_pos (α:=ℝ) |>.mpr ha')
  have hh : BeaconWitness.factor C * BeaconBound.ratio N ≤ a / 512 := by linarith only [h₁,h₂]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N),h₃]

end
end BeaconNormal
