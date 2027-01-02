import GoldbachPolarCompress
import GoldbachPolarExamples
import GoldbachPolarScreen

/-!
# U4 is equivalent to the existence of bounded integer lists
-/

namespace PolarFinal
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual PolarReduction PolarMix PolarWalk PolarApprox PolarLength PolarVotes

def Lists (k : ℕ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D : Finset ℕ, ready N D → B*scale N < D.card →
      Short N D (tolerance C N) (lengthAt k N)

theorem converse {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, ready N D →
      ¬Short N D (tolerance C N) (lengthAt k N) →
      ∃ A, Shape N D A ∧ ∀ z ∈ bank N,
        ‖total A z - total D z‖ ≤ tolerance (larger C k) N + ε * sqrt N := by
  have hp : 0 ≤ larger C k := by unfold larger;positivity
  filter_upwards [PolarCompress.eventual hc k,PolarFine.realize hp he] with N h₁ h₂
  intro D hd hs
  exact h₂ _ hd (by by_contra h;exact hs (h₁ _ hd h))

theorem equivalent (k : ℕ) : Published ↔ Lists k := by
  constructor
  · intro h C hc
    have hp : 0 ≤ larger C k := by unfold larger;positivity
    obtain ⟨B,hB,hh⟩ := PolarReduction.relaxed_iff.mp h (larger C k) hp
    refine ⟨B,hB,?_⟩
    filter_upwards [hh,PolarCompress.eventual hc k] with N hb ht
    intro he D hd hk
    exact ht D hd fun hf => hk.not_ge (hb he D hd hf)
  intro h
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨B,hB,hh⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with N hn
  intro he D A hs ht
  refine (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans ?_
  by_contra! hk
  exact PolarVotes.sound hs ht (hn he D (PolarDomain.split hs).1 hk)

end
end PolarFinal
