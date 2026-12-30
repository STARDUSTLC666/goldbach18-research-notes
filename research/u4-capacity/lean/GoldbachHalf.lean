import GoldbachAbundance

/-!
# Explicit consequences at and around one half
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent PartialCover
open scoped Classical
noncomputable section

theorem tiny_iff {C : ℕ → ℝ} {k : ℕ → ℕ} {δ : ℕ → ℝ}
    (hg : grows C) (hk : allowed k) (hd : OrientedRepair.below k δ)
    (hz : PsiWindow.PrimitiveLine) :
    capacity C k δ ↔ ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  constructor
  · intro h
    obtain ⟨b,hb,h'⟩ := necessary hg hk hz h
    filter_upwards [h',hd (b/2) (by positivity),hk] with N hn hu hv
    intro he
    by_contra hr
    have hp : 0 < (k N:ℝ) := by exact_mod_cast hv.1
    linarith only [hu,hn he hr,mul_pos hb hp]
  intro h
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h] with N hn
  intro he D A hs _ hf _
  exact (blocked hs hf (hn he)).elim

theorem constant {c : ℝ} (hc : 0 < c) : grows (fun _ => c) :=
  roots.const_mul_atTop hc

theorem one_allowed : allowed (fun _ => 1) := by
  filter_upwards [grow₂.eventually (eventually_ge_atTop 1)] with N h
  simpa using h

def tiny (N : ℕ) := (ell N ^ 2)⁻¹

theorem below_tiny : OrientedRepair.below (fun _ => 1) tiny := by
  intro b hb
  filter_upwards [grow₂.eventually (eventually_ge_atTop b⁻¹),
    grow₂.eventually (eventually_gt_atTop 0)] with N h he
  change ell N * (ell N ^ 2)⁻¹ ≤ b*((1:ℕ):ℝ)
  rw [Nat.cast_one,mul_one,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have h' := (inv_le_iff_one_le_mul₀ hb).mp h
  linarith only [mul_le_mul_of_nonneg_right h' he.le]

theorem fixed_iff {c : ℝ} (hc : 0 < c) (hz : PsiWindow.PrimitiveLine) :
    capacity (fun _ => c) (fun _ => 1) tiny ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N :=
  tiny_iff (constant hc) one_allowed below_tiny hz

theorem moving_iff (hz : PsiWindow.PrimitiveLine) :
    capacity exampleExponent (fun _ => 1) tiny ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N :=
  tiny_iff example_grows one_allowed below_tiny hz

theorem fixed_abundance {c : ℝ} (hc : 0 < c)
    (h : LaneBound.Capacity c (OrientedRepair.extended (fun _ => 1) tiny))
    (hz : PsiWindow.PrimitiveLine) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (1-η)*(√N*log N^c) < ((representations N).card:ℝ) :=
  OrientedRepair.abundance (constant hc) (Eventually.of_forall (fun _ => le_rfl))
    one_allowed below_tiny h hz hη

end
end PartialCover
