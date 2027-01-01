import GoldbachArcRecover

/-!
# A single fixed-radius disk at a single large prime is equivalent to U4
-/

namespace ArcRemaining
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcDisk OrbitBand OrbitSquare MaskCapacity ArcBudget

def Window (C B δ : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∃ q : ℕ, ∃ (_ : NeZero q), band N (log (log N)) q ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ localEnergy q D A z δ ≤ B*N*base N

def Fixed : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ δ ≤ 1 ∧ Window C B δ

def Radius (δ : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, 0 < B ∧ Window C B δ

theorem subset (q : ℕ) [NeZero q] (D A : Finset ℕ) (z : ℂ) (δ : ℝ) :
    localEnergy q D A z δ ≤ unweighted q D A := by
  rw [unweighted,mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => nonneg _ _ _

theorem sufficient (h : Fixed) : Published := by
  apply OrbitCriterion.exact_single.mpr
  intro C hc
  obtain ⟨B,δ,hB,hd,hl,hw⟩ := h C hc
  have hp := ArcBudget.pos hc
  refine ⟨(20*B + 25*factor C)/δ,by positivity,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hw,ArcBand.odd,ArcRecover.main hc,
    hg.eventually (eventually_ge_atTop (160/δ))] with N hu ho hr hn
  intro he D A hs ht
  obtain ⟨q,hz,hb,z,hs',h⟩ := hu he D A hs ht
  refine ⟨q,hz,hb,?_⟩
  obtain ⟨hq,hq'⟩ := ho q hb
  have hj : 160 ≤ δ*log N := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp hn
  have hk := hr D A hs ht q hz hq' hq z hs' δ hd hl hj
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith only [hk,h]

theorem necessary (h : Published) (δ : ℝ) : Radius δ := by
  intro C hc
  obtain ⟨B,hB,hw⟩ := OrbitCriterion.exact_single.mp h C hc
  refine ⟨B,hB,?_⟩
  unfold Window
  filter_upwards [hw] with N hu
  intro he D A hs ht
  obtain ⟨q,hz,hb,hq⟩ := hu he D A hs ht
  exact ⟨q,hz,hb,1,norm_one,(subset q D A 1 δ).trans hq⟩

theorem fixed_of {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) (h : Radius δ) : Fixed := by
  intro C hc
  obtain ⟨B,hB,hh⟩ := h C hc
  exact ⟨B,δ,hB,hd,hl,hh⟩

theorem exact_fixed : Published ↔ Fixed :=
  ⟨fun h => fixed_of zero_lt_one le_rfl (necessary h 1),sufficient⟩

theorem exact_radius {δ : ℝ} (hd : 0 < δ) (hl : δ ≤ 1) :
    Published ↔ Radius δ :=
  ⟨fun h => necessary h δ,fun h => sufficient (fixed_of hd hl h)⟩

end
end ArcRemaining
