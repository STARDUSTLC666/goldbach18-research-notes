import GoldbachWavePrune

/-!
# A common large subfamily for all centers and all coefficient vectors
-/

namespace WaveClean
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WavePrune WaveUnits SignalLift ProfileDivisors OrbitBand OrbitSieve MaskCapacity

def discard (q H : ℕ) (D A : Finset ℕ) :=
  ((((losses q D ∪ losses q A) ∪ cuts q H D D) ∪ cuts q H D A) ∪
    cuts q H A D) ∪ cuts q H A A

def keep (q H : ℕ) (D A : Finset ℕ) := (D ∪ A) \ discard q H D A

theorem subset (q H : ℕ) (D A : Finset ℕ) : keep q H D A ⊆ D ∪ A := sdiff_subset

theorem free (q H : ℕ) (D A : Finset ℕ) : Clean q H (keep q H D A) := by
  constructor
  · intro x hx
    obtain ⟨hu,he⟩ := mem_sdiff.mp hx
    by_contra h
    apply he
    simp only [discard,mem_union,losses,mem_filter]
    exact (mem_union.mp hu).elim
      (fun hd => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hd,h⟩)))))
      (fun ha => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨ha,h⟩)))))
  intro x hx y hy
  obtain ⟨hu,he⟩ := mem_sdiff.mp hx
  simp only [discard,mem_union,not_or] at he
  rcases mem_union.mp hu with h₁|h₁ <;>
    rcases mem_union.mp (subset _ _ _ _ hy) with h₂|h₂
  · exact avoid h₁ h₂ he.1.1.1.2
  · exact avoid h₁ h₂ he.1.1.2
  · exact avoid h₁ h₂ he.1.2
  exact avoid h₁ h₂ he.2

def fee (C : ℝ) (H : ℕ) := 4*(8+4*price C H)

theorem pos {C : ℝ} (hc : 0 ≤ C) (H : ℕ) : 0 < fee C H := by
  have := OrbitSieve.positive hc
  unfold fee WavePrune.price ArcCount.constant
  positivity

theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, ∀ (_ : NeZero q), band N (log (log N)) q →
      ∀ H : ℕ, (∀ j ∈ Icc 1 H, 2^j ≤ level N ^ 3) →
      ((discard q H D A).card:ℝ) ≤ fee C H * scale N := by
  filter_upwards [WavePrune.cost hc,WaveUnits.loss hc,ArcBand.odd,
    ProfileSquares.asymptotics] with N h hw ho hn
  intro D A hs ht q hz hb H hm
  obtain ⟨ho,hq⟩ := ho q hb
  have hd : Side D A D := Or.inl (Subset.refl _)
  have ha : Side D A A := Or.inr (Subset.refl _)
  have h₁ (X : Finset ℕ) (hx : Side D A X) :
      (q.totient:ℝ)*(losses q X).card ≤ N*(4*base N) :=
    mul_le_mul (by exact_mod_cast (Nat.totient_le q).trans hq)
      (hw D A hs ht X hx q hz hq) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₂ (X Y : Finset ℕ) (hx : Side D A X) (hy : Side D A Y) :=
    h D A hs ht X Y hx hy q (NeZero.pos q) hq ho H hm
  have hu (X Y : Finset ℕ) : (X ∪ Y).card ≤ X.card + Y.card := card_union_le _ _
  have hj : (discard q H D A).card ≤ (losses q D).card+(losses q A).card+
      (cuts q H D D).card+(cuts q H D A).card+(cuts q H A D).card+(cuts q H A A).card :=
    (hu _ _).trans (Nat.add_le_add_right ((hu _ _).trans (Nat.add_le_add_right
      ((hu _ _).trans (Nat.add_le_add_right ((hu _ _).trans
        (Nat.add_le_add_right (hu _ _) _)) _)) _)) _)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hj
  push_cast at hv
  have he : (q.totient:ℝ)*(discard q H D A).card ≤ (8+4*price C H)*N*base N := by
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) q.totient),
      h₁ D hd,h₁ A ha,h₂ D D hd hd,h₂ D A hd ha,h₂ A D ha hd,h₂ A A ha ha]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn.1 : (0:ℝ) < N)
  rw [← base_scale,fee]
  linarith only [mul_le_mul_of_nonneg_right (OrbitBand.lower hb hn.2.2.1)
    (Nat.cast_nonneg (α:=ℝ) (discard q H D A).card),
    mul_le_mul_of_nonneg_right he (Real.log_nonneg hn.2.1)]

end
end WaveClean
