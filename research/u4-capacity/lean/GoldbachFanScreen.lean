import GoldbachFanVote

/-!
# A bound from the deleted primes without specifying the composite set
-/

namespace FanScreen
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanResidue RootPacking RootLengths FanBudget ProfileTransfer TileBlock TilePartition TileSize TilePrimes

def limit (N : ℕ) := log N * unitError N
def cheap (N : ℕ) (D : Finset ℕ) (Z : ℕ → Finset ℕ) :=
  ∀ q ∈ moduli N, ((selected (FanVote.label N q) (Z q) D).card:ℝ) ≤ limit N

def eligible (C : ℝ) (N : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (Z : ℕ → Finset ℕ) :=
  (catalog C N).filter fun x => x < N ∧ N-x ∉ original N \ D ∧ FanVote.low N w Z x

def classes (C : ℝ) (N : ℕ) (D : Finset ℕ) (q : ℕ) :=
  scarce (limit N / (catalog C N).card) (FanVote.label N q) (catalog C N) D

def loss (N : ℕ) := (N:ℝ) / log N ^ 3

variable {C : ℝ} {N : ℕ} {D A : Finset ℕ} {w : ℕ → ℝ} {Z : ℕ → Finset ℕ}

theorem canonical (C : ℝ) (N : ℕ) (D : Finset ℕ) : cheap N D (classes C N D) := by
  have h : 0 ≤ limit N := by
    unfold limit unitError
    have := log_natCast_nonneg N
    positivity
  intro q _
  refine (price (δ:=limit N / (catalog C N).card) (by positivity) (FanVote.label N q)
    (catalog C N) D).trans ?_
  by_cases hz : ((catalog C N).card:ℝ) = 0
  · simpa [hz] using h
  exact (div_mul_cancel₀ _ hz).le

theorem compatible (hs : Shape N D A) {x : ℕ} (hx : x ∈ A) :
    x < N ∧ N-x ∉ original N \ D := by
  refine ⟨(hs.2.1 x hx).2.1,fun he => hs.2.2.2 x (mem_union_right _ hx) _
    (mem_union_left _ he) (Nat.add_sub_of_le (hs.2.1 x hx).2.1.le)⟩

theorem outside (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ w Z, FanVote.weights N w → cheap N D Z →
      ((A \ eligible C N D w Z).card:ℝ) ≤ 684 * loss N := by
  filter_upwards [RootPacking.simultaneous hc,FanPool.outside hc,ProfileSquares.asymptotics]
    with N hp ht hn
  intro D A hs hh w Z hw hz
  obtain ⟨P,hP⟩ := hp D A hs hh
  have hu : A \ eligible C N D w Z ⊆
      (A \ catalog C N) ∪ (A.filter fun x => ¬FanVote.low N w Z x) := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_sdiff.mp ha
    by_cases h : a ∈ catalog C N
    · obtain ⟨h₁,h₂⟩ := compatible hs ha
      exact mem_union_right _ (mem_filter.mpr ⟨ha,fun he =>
        hx (mem_filter.mpr ⟨h,h₁,h₂,he⟩)⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  have hl := zero_lt_one.trans_le hn.2.1
  have hm : ((A \ catalog C N).card:ℝ) ≤ 12 * loss N := by
    apply le_of_mul_le_mul_right _ hl
    exact (ht _ _ hs (pass hh)).trans_eq (by unfold FanScale.J loss;field_simp)
  refine (hv.trans (add_le_add hm (FanVote.bound hs hP hw Z hz))).trans_eq ?_
  unfold limit loss error unitError
  field_simp
  ring

theorem tables (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ w Z, FanVote.weights N w → cheap N D Z → ∀ g T,
      Tiling (rows C N) (depth N) g A T →
      (T.card:ℝ)*volume C N ≤ (eligible C N D w Z).card + 684 * loss N := by
  filter_upwards [outside hc] with N h
  intro D A hs ht w Z hw hz g T hT
  rw [← Nat.cast_mul,← TileVolume.count hT]
  have he := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card hT.sub).trans (card_le_card_sdiff_add_card (t:=eligible C N D w Z)))
  rw [Nat.cast_add,add_comm] at he
  exact he.trans (add_le_add le_rfl (h _ _ hs ht w Z hw hz))

end
end FanScreen
