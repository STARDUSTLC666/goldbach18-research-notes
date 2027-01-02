import GoldbachBeaconLevels

/-!
# A nonprincipal character that fails on the same squarefree modulus
-/

namespace BeaconWitness
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open BeaconLevels BeaconBound BeaconCells FanScale FanFactor

def detectable (a N : ℕ) (D A : Finset ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ Squarefree q ∧ N.Coprime q ∧ (q:ℝ) ≤ (log N)^(a*32) ∧
    (q:ℝ) ≤ sqrt N ∧
    threshold a N < |((fiber q (N % q) D).card:ℝ) - (fiber q (N % q) A).card| ∧
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ threshold a N < ‖test χ A - test χ D‖

def factor (C : ℝ) := 4 * cost C + 1

variable {C : ℝ} {N a : ℕ} {D A : Finset ℕ}

theorem find (hp : Principal C N D A)
    (ht : tolerance C N < threshold a N)
    (hx : (BeaconLevels.limit a N:ℝ)^32 ≤ (log N)^(a*32))
    (hu : (log N)^(a*32) ≤ sqrt N)
    (hf : ¬quiet N (BeaconLevels.limit a N ^ 32) D A (threshold a N)) :
    detectable a N D A := by
  unfold quiet at hf
  push Not at hf
  obtain ⟨q,hq,he,hs,hc,hd⟩ := hf
  have hw := (Nat.cast_le (α:=ℝ) |>.mpr he)
  rw [Nat.cast_pow] at hw
  have hb := hw.trans hx
  have hq' := hb.trans hu
  refine ⟨q,hq,hs,hc,hb,hq',hd,?_⟩
  have : NeZero q := ⟨hq.ne'⟩
  by_contra! hh
  apply hd.not_ge
  rw [abs_sub_comm]
  refine unit_discrepancy (Nat.mod_lt _ hq) (units (Nat.mod_modEq N q).symm hc) ?_
  intro χ
  by_cases h : χ = 1
  · rw [h]
    exact (hp q hq hq').trans ht.le
  exact hh χ h

theorem detect (hc : 0 ≤ C) (ha : 1 ≤ a) :
    ∀ᶠ N : ℕ in atTop, Even N →
      factor C * BeaconBound.ratio N * J N < a * ((representations N).card:ℝ) →
      tolerance C N < threshold a N ∧
      ∀ D A, Shape N D A → Principal C N D A → detectable a N D A := by
  filter_upwards [levels ha,BeaconLevels.high C a,remainder a,bound hc,ProfileSquares.asymptotics]
    with N hu ht hr hb hn
  intro he hlarge
  refine ⟨ht,?_⟩
  intro D A hs hp
  obtain ⟨hx,hx',hw,hq,hq',hh⟩ := hu
  refine find hp ht hq hq' ?_
  intro hf
  have hl := zero_lt_one.trans_le hx.2.1
  have hn' := hn.1
  have he' := zero_le_one.trans (UniformPairs.factor_one N)
  have hv : 0 ≤ cost C * BeaconBound.ratio N * J N :=
    mul_nonneg (mul_nonneg (BeaconBound.basic hc).le he') (FanScale.positive hn' hn.2.1).le
  have h := hb he _ hx hx' D A hs hp _ (by unfold threshold;positivity) hf
  have hm : (a:ℝ) * (cost C * BeaconBound.ratio N * J N * log (log N) / log (BeaconLevels.limit a N)) ≤
      2 * (cost C * BeaconBound.ratio N * J N) := by
    rw [← mul_div_assoc,div_le_iff₀ hl]
    linarith only [mul_le_mul_of_nonneg_left hw hv]
  have ha' : 0 ≤ (a:ℝ) := Nat.cast_nonneg _
  unfold factor at hlarge
  linarith only [hlarge,hm,hr,mul_le_mul_of_nonneg_left h ha',mul_le_mul_of_nonneg_left hh ha']

theorem necessary (hc : 0 ≤ C) (ha : 1 ≤ a) :
    ∀ᶠ N : ℕ in atTop, PairFrequency.admissible C N →
      a * ((representations N).card:ℝ) ≤ factor C * BeaconBound.ratio N * J N := by
  filter_upwards [detect hc ha] with N h
  rintro ⟨he,D,A,hs,ht⟩
  by_contra! hg
  obtain ⟨hu,hf⟩ := h he hg
  have hp : Principal C N D A := by
    intro q hq hb
    have : NeZero q := ⟨hq.ne'⟩
    exact ht q 1 hb
  obtain ⟨q,hq,_,_,_,hb,_,χ,_,hx⟩ := hf D A hs hp
  have : NeZero q := ⟨hq.ne'⟩
  exact hx.not_ge ((ht q χ hb).trans hu.le)

end
end BeaconWitness
