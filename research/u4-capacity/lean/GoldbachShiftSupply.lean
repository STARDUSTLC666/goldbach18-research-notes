import GoldbachShiftPack

/-!
# Two whole shifted copies in the deleted primes at the dimensions of version 30
-/

namespace ShiftSupply
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftReserve ShiftSlice ShiftGeometry ShiftPair ShiftPack RootLengths FanBudget FanScreen TileBlock TilePartition TileSupply TilePrimes TileSize MaskCapacity

def fee (N : ℕ) := 15*base N + 684 * loss N

theorem supply {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ w Z, FanVote.weights N w → cheap N D Z →
      ∀ p ∈ moduli N, ∀ q ∈ moduli N, ∀ tag, palette N tag A →
      ∃ T f g, twinned C N p q (A ∩ eligible C N D w Z) D D tag f g T ∧
        ((A \ cover T).card:ℝ) ≤ fee N := by
  filter_upwards [geometry hc,ProfileSquares.asymptotics,ShiftPlenty.toll,
    RootPacking.simultaneous hc,FanScreen.outside hc] with N hg hn ht hp ho
  intro D A hs hh w Z hw hz p h₁ q h₂ tag hm
  obtain ⟨P,hP⟩ := hp D A hs hh
  let U := A ∩ eligible C N D w Z
  have ha : U ⊆ A := inter_subset_left
  have hu : U ⊆ catalog C N := inter_subset_right.trans (filter_subset _ _)
  have hd : ∀ d ∈ D, d < N := fun _ hd => (hs.1 _ hd).2
  obtain ⟨T,f,g,hT,hc'⟩ := cover_two hg hn.1 ht h₁ h₂ (fun _ hx => (hs.2.1 _ hx).2.1)
    hm U ha hu D D (start hs hP h₁ ha) (start hs hP h₂ ha) hd hd
  refine ⟨T,f,g,hT,?_⟩
  have he : A \ U = A \ eligible C N D w Z := by ext;simp [U]
  rw [TileGreedy.losses ha hT.1.sub,he,add_comm]
  exact add_le_add hc' (ho D A hs hh w Z hw hz)

theorem stable {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ w Z, FanVote.weights N w → cheap N D Z →
      ∀ p ∈ moduli N, ∀ q ∈ moduli N, ∀ tag, palette N tag A →
      ∃ R f g, twinned C N p q (A ∩ eligible C N D w Z) D D tag f g R ∧ robust C N R ∧
        (D.card:ℝ) ≤ (R.card:ℝ)*volume C N + (charge C + 699) * scale N := by
  filter_upwards [supply hc,FanBudget.reduce hc,ProfileSquares.asymptotics] with N h hr hn
  intro D A hs hh w Z hw hz p hp q hq tag hm
  obtain ⟨T,f,g,hT,hl⟩ := h D A hs hh w Z hw hz p hp q hq tag hm
  have ht : Tiling (rows C N) (depth N) tag A T := hT.1.mono inter_subset_left
  obtain ⟨R,hs',hd,_,he⟩ := hr D A hs (pass hh) _ _ ht
  refine ⟨R,f,g,ShiftPack.mono hT (Subset.refl _) hs',hd,?_⟩
  have hx : ((A \ cover T).card:ℝ) + (cover T).card = D.card := by
    rw [hs.2.2.1]
    exact_mod_cast card_sdiff_add_card_eq_card ht.sub
  rw [TileVolume.count ht,← card_sdiff_add_card_eq_card hs',Nat.cast_mul,Nat.cast_add] at hx
  have hb : base N ≤ scale N := by
    rw [← base_scale]
    exact le_mul_of_one_le_left (base_nonneg hn.2.1) hn.2.2.1
  have hy : loss N ≤ base N := div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hn.2.2.1) (by have := hn.2.1;positivity)
  unfold fee at hl
  linarith only [hx,he,hl,hb,hy]

end
end ShiftSupply
