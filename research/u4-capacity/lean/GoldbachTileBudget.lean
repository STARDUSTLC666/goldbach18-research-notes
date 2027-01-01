import GoldbachTileAggregate

/-!
# One uniform budget for the full swap and for the sum over blocks
-/

namespace TileBudget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TileParts TileAggregate OrbitSquare OrbitPhase OrbitCount SignalLift WaveUnits MaskCapacity

def bound (C : ℝ) (N : ℕ) := WaveDiagonal.charge C * N * base N

def Control (C : ℝ) (N : ℕ) (D A : Finset ℕ) :=
  ∀ X Y : Finset ℕ, Side D A X → Side D A Y → ∀ p : ℕ, ∀ (_ : NeZero p), p ≤ N →
    p.totient * ((links p X Y).card:ℝ) + p.totient * ((losses p Y).card:ℝ) ≤ bound C N

theorem control {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → Control C N D A := by
  filter_upwards [OrbitAverage.internal hc,WaveUnits.loss hc] with N hh hl
  intro D A hs ht X Y hx hy p hz hp
  have h := hh D A hs ht X hx Y hy p (NeZero.pos p)
  have g := mul_le_mul (Nat.cast_le (α:=ℝ) |>.mpr ((Nat.totient_le p).trans hp))
    (hl D A hs ht Y hy p hz hp) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (add_le_add h g).trans_eq (by unfold bound WaveDiagonal.charge; ring)

variable {C : ℝ} {N m p : ℕ} {D A X Y : Finset ℕ} {T : Finset Table} {F G : Blocks}

theorem subset_energy [NeZero p] (hs : Shape N D A) (hc : Control C N D A)
    (hp : p ≤ N) (hx : X ⊆ A) (hy : Y ⊆ D) :
    |unweighted p Y X - p.totient * ((X.card:ℝ)+Y.card)| ≤ 4*bound C N := by
  have hd : Disjoint X Y := (OrbitSquare.disjoint hs).symm.mono hx hy
  refine (TileAggregate.error hd p).trans ?_
  have hb (U V : Finset ℕ) (hu : Side D A U) (hv : Side D A V) :=
    (TileAggregate.entry p U V).trans (hc U V hu hv p inferInstance hp)
  have h₁ : Side D A X := Or.inr hx
  have h₂ : Side D A Y := Or.inl hy
  linarith only [hb X X h₁ h₁,hb X Y h₁ h₂,hb Y X h₂ h₁,hb Y Y h₂ h₂]

theorem pieces [NeZero p] (hs : Shape N D A) (hc : Control C N D A)
    (hp : p ≤ N) (hf : Part N m A T F) (hg : Part N m D T G) :
    ∑ b ∈ T, |unweighted p (G b) (F b) - p.totient * ((m:ℝ)+m)| ≤ 4*bound C N := by
  have hd (b : Table) (hb : b ∈ T) : Disjoint (F b) (G b) :=
    (OrbitSquare.disjoint hs).symm.mono (hf.sub hb) (hg.sub hb)
  have h := sum_le_sum (s:=T) fun b hb => TileAggregate.error (hd b hb) p
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at h
  have h₁ : Side D A A := Or.inr (Subset.refl _)
  have h₂ : Side D A D := Or.inl (Subset.refl _)
  have he := (all_entries hf hf p).trans (hc A A h₁ h₁ p inferInstance hp)
  have hi := (all_entries hf hg p).trans (hc A D h₁ h₂ p inferInstance hp)
  have hj := (all_entries hg hf p).trans (hc D A h₂ h₁ p inferInstance hp)
  have hk := (all_entries hg hg p).trans (hc D D h₂ h₂ p inferInstance hp)
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h.trans ?_)
  · intro b hb
    rw [hf.size b hb,hg.size b hb]
  · linarith only [he,hi,hj,hk]

end
end TileBudget
