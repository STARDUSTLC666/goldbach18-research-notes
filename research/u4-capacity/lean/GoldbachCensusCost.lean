import GoldbachCensusShort
import GoldbachCensusExtend

/-!
# Matching the leading screen count up to a constant, with target-scale error
-/

namespace CensusCost
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows CensusScale CensusWindow CensusScreen CensusAvoid CensusShort FanScale

variable {C : ℝ} {N : ℕ} {Q : Finset ℕ}

theorem small_error (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, M*scale N ≤ J N / 512 := by
  filter_upwards [TwistLevels.logpower 2 (512*M),ProfileSquares.asymptotics] with N h hn
  change 512*M*log (log N)^2 ≤ log N at h
  have hl := zero_lt_one.trans_le hn.2.1
  have hp := hn.1
  unfold scale J
  field_simp
  linarith only [h]

theorem obstruction (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Q, allowed N Q →
      (budget C N:ℝ) + J N/256 ≤ price C N Q +
        16384*Q.card*tolerance C N + (48*FreeMain.coeff C+2)*scale N := by
  have ha : 0 ≤ a C := by unfold a;positivity
  filter_upwards [CensusWindow.ready hc,FanGlobal.ready (a C),
    FanRange.bounds (C:=a C) ha (by linarith),CensusAvoid.cost hc] with N h hg hs hb
  intro he Q hq
  have hv := free_slots h hg hs.2.1 hq
  have hu : ((EchoCap.slots N Q).card:ℝ) ≤ price C N Q := Nat.cast_le.mpr (Nat.le_add_right _ _)
  linarith only [hv,hu,hb he,CensusCrop.surplus hc h]

theorem lower (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Q, allowed N Q →
      (price C N Q:ℝ) ≤ budget C N + B*scale N →
      countScale C N / 8388608 ≤ Q.card := by
  filter_upwards [obstruction hc,small_error (48*FreeMain.coeff C+2+B),ProfileSquares.asymptotics]
    with N h hs hn
  intro he Q hq hp
  have hl := zero_lt_one.trans_le hn.2.1
  have hv := hn.1
  have ht : 0 < tolerance C N := by unfold tolerance;positivity
  apply le_of_mul_le_mul_right _ ht
  linarith only [h he Q hq,hp,hs,(CensusWindow.identity (C:=C) hn.1 hn.2.1).1]

theorem upper (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, allowed N (screens C N) ∧
      ((screens C N).card:ℝ) ≤ 24*countScale C N ∧
      (price C N (screens C N):ℝ) ≤ budget C N + scale N := by
  filter_upwards [canonical hc,CensusExtend.factors_bound] with N h hf
  refine ⟨admitted C N,h,?_⟩
  have hs := (Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show screens C N ⊆ factors N from filter_subset _ _))).trans hf
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (CensusScreen.upper C N)
  rw [Nat.cast_add] at hu
  exact hu.trans (add_le_add le_rfl hs)

theorem order (hc : 0 ≤ C) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Q, allowed N Q →
      (price C N Q:ℝ) ≤ budget C N + B*scale N →
      sqrt N / (8388608*log N^(C+2)) ≤ (Q.card:ℝ) := by
  filter_upwards [lower hc B,ProfileSquares.asymptotics] with N h hn
  intro he Q hq hp
  refine le_trans (le_of_eq ?_) (h he Q hq hp)
  have ht := zero_lt_one.trans_le hn.2.1
  rw [countScale,(basic hn.2.1).1,show C+2=C+1+1 by ring,rpow_add_one ht.ne']
  field_simp

end
end CensusCost
