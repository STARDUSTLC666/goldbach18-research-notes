import GoldbachPolarDual

/-!
# The relaxed problem and the separating-polynomial problem are both equivalent to U4
-/

namespace PolarReduction
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm PolarPrize PolarEdge PolarDual

def Reduced : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D : Finset ℕ, ready N D → Fractional N D (tolerance C N) → (D.card:ℝ) ≤ B*scale N

def Separation : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D : Finset ℕ, ready N D → B*scale N < D.card → Certificate N D (tolerance C N)

theorem relaxed_iff : Published ↔ Reduced := by
  constructor
  · intro h C hc
    obtain ⟨B,H,hB,_,hi⟩ := h (C+2) (by positivity)
    refine ⟨B,hB,?_⟩
    filter_upwards [PolarCoarse.first hc,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)] with N hq hn
    intro he D hd hf
    obtain ⟨A,hs,ht⟩ := hq D hd hf
    have hh := hi N D A he hn hs.1 hs.2.1 hs.2.2.1
      ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
    exact hh.trans_eq (by unfold scale;ring)
  intro h C hc
  obtain ⟨B,hB,hh⟩ := h C hc
  obtain ⟨n,hn⟩ := eventually_atTop.mp hh
  refine ⟨B,max (exp 4) (n:ℝ),hB,le_max_left _ _,?_⟩
  intro N D A he hN hd ha hk hp ht
  have hs : Shape N D A := ⟨hd,ha,hk,(PrimitiveTests.shape_pair N D A).mp hp⟩
  have hl : n ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  exact (hn N hl he D (PolarDomain.split hs).1 (relax hs ht)).trans_eq (by unfold scale;ring)

theorem equivalent : Published ↔ Separation := by
  rw [relaxed_iff]
  constructor
  · intro h C hc
    obtain ⟨B,hB,hh⟩ := h C hc
    refine ⟨B,hB,?_⟩
    filter_upwards [hh] with N hn
    intro he D hd hk
    have hT : 0 ≤ tolerance C N := by
      unfold tolerance
      have := Real.log_natCast_nonneg N
      positivity
    exact exists_of_absent hT fun hf => hk.not_ge (hn he D hd hf)
  intro h C hc
  obtain ⟨B,hB,hh⟩ := h C hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with N hn
  intro he D hd hf
  by_contra! hk
  obtain ⟨a,w,ha⟩ := hn he D hd hk
  exact ha.not_ge (no_margin hd hf a w)

end
end PolarReduction
