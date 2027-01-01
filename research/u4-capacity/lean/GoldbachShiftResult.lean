import GoldbachShiftStrong

/-!
# A common exponent works simultaneously for all screens, colours and modulus pairs
-/

namespace ShiftResult
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftCode ShiftReserve ShiftPair ShiftLinks RootLengths FanBudget FanScreen TileBlock TilePartition TileSupply TileSize MaskCapacity ShiftAxis ShiftDecay ShiftSupply

def rich (C : ℝ) (N k p q : ℕ) (U D : Finset ℕ) (tag f g : ℕ → ℕ)
    (T : Finset Table) : Prop :=
  twinned C N p q U D D tag f g T ∧ ∀ x ∈ cover T, links k U D x (f x) (g x)

def Complete (c C : ℝ) (N : ℕ) : Prop :=
  ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ w Z, FanVote.weights N w → cheap N D Z →
    ∀ p ∈ moduli N, ∀ q ∈ moduli N, ∀ tag, palette N tag A →
    ∃ T f g, rich C N (order c N) p q (A ∩ eligible C N D w Z) D tag f g T ∧
      ((A \ cover T).card:ℝ) ≤ fee N

theorem at_one {c C : ℝ} (hc : 0 ≤ C) (h : 0 < c) {B : ℝ}
    (input : ∀ n : ℕ, 1 ≤ n → ∀ S : Finset ℕ, S ⊆ range n →
      ShiftIndependent.free S → (S.card:ℝ) ≤ B*(n:ℝ)^(1-c)) :
    ∀ᶠ N : ℕ in atTop, Complete c C N := by
  filter_upwards [ShiftGeometry.geometry hc,ProfileSquares.asymptotics,ShiftPlenty.toll,
    RootPacking.simultaneous hc,FanScreen.outside hc,ShiftDecay.budget hc h (le_max_right B 0),
    ShiftLinks.threshold] with N hg hn ht hp ho hb hl
  have ha : abundant C N (order c N) := by
    refine ⟨fun U hu => ?_,hl⟩
    refine (ShiftAxis.loss (c:=c) (B:=max B 0) hu rfl ?_ _).trans hb
    intro S hs hf
    exact (input _ (Nat.succ_pos _) S hs hf).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro D A hs hh w Z hw hz p h₁ q h₂ tag hm
  obtain ⟨P,hP⟩ := hp D A hs hh
  let U := A ∩ eligible C N D w Z
  have hu : U ⊆ A := inter_subset_left
  have hi : U ⊆ catalog C N := inter_subset_right.trans (filter_subset _ _)
  have hd : ∀ d ∈ D, d < N := fun _ hd => (hs.1 _ hd).2
  have hc' : palette N tag U := (Nat.cast_le.mpr (card_le_card (image_subset_image hu))).trans hm
  obtain ⟨T,f,g,hT,hw',hk⟩ := ShiftStrong.pack hg hn.1 ht h₁ h₂ ha
    (fun x hx => (hs.2.1 _ (hu hx)).2.1) hc' hd U (Subset.refl _) hi D D
    (start hs hP h₁ hu) (start hs hP h₂ hu) (Subset.refl _) (Subset.refl _)
  refine ⟨T,f,g,⟨hT,hw'⟩,?_⟩
  have he : A \ U = A \ eligible C N D w Z := by ext;simp [U]
  rw [TileGreedy.losses hu hT.1.sub,he,add_comm]
  exact add_le_add hk (ho D A hs hh w Z hw hz)

theorem all (h : ShiftIndependent.Power) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, 0 ≤ C → ∀ᶠ N : ℕ in atTop, Complete c C N := by
  obtain ⟨c,B,hc,h⟩ := h
  exact ⟨c,hc,fun _ hC => at_one hC hc h⟩

end
end ShiftResult
