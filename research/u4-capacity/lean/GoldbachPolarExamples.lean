import GoldbachPolarPressure

/-!
# Nonprincipal weight is necessary on a density-one family of indices
-/

namespace PolarExamples
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix

def hard (C B : ℝ) (N : ℕ) : Prop :=
  ∃ D : Finset ℕ, ready N D ∧ B*scale N < D.card ∧
    (∃ A, Shape N D A ∧ FanFactor.Principal C N D A) ∧
    ∀ T a : ℝ, ∀ w : Values N, Wins N D T a w →
      (T - tolerance C N) * PolarForm.price w < 2*D.card*PolarPressure.active w

theorem force {C B : ℝ} {N : ℕ} (h : FanSharp.excess C B N) :
    hard C B N := by
  obtain ⟨S,⟨_,ht,D,hs,hp⟩,he⟩ := h
  have hk : (D.card:ℝ) = S.card * (TilePrimes.volume C N:ℝ) := by
    rw [hs.2.2.1,TileVolume.count ht,Nat.cast_mul]
  exact ⟨D,(PolarDomain.split hs).1,he.trans_eq hk.symm,⟨_,hs,hp⟩,
    fun _ _ _ hw => PolarPressure.necessary hs hp hw⟩

theorem density {C ε : ℝ} (hc : 0 ≤ C) (B : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      ((FanDensity.failures (fun i => hard C B (2*i)) X).card:ℝ) ≤ ε*X := by
  filter_upwards [FanSharp.obstruction hc B he] with X hx
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hx
  intro i hi
  obtain ⟨hh,hu⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hh,fun h => hu (force h)⟩

end
end PolarExamples
