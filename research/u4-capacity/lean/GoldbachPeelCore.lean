import GoldbachPeelFans

/-!
# An internally supported subset with one loss for all first primes
-/

namespace PeelCore
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PeelStable PeelFans PeelBranch PeelUniform BranchPacking PairedAsymptotic
  MaskCapacity FreeCoverage SparseFamily
open MarkedUniform (levelZ)

def inside (C : ℝ) (N : ℕ) (V U : Finset ℕ) :=
  U ⊆ V ∧ controlled C N U ∧ rough (levelZ N) U

def fee (C : ℝ) (b : ℕ) := 30 + 5 * widthCost C b

theorem fee_pos {C : ℝ} (hc : 0 ≤ C) (b : ℕ) : 0 < fee C b := by
  have := PeelBranch.positive hc b
  unfold fee
  positivity

theorem select {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V f, layer C N D A V f → ∀ S ⊆ D, ∀ B : ℝ, 0 ≤ B →
    ∃ U ⊆ S, inside C N V U ∧ stable N B U ∧
      (S.card:ℝ) ≤ U.card + 30*scale N + 5*log (log N)*B := by
  filter_upwards [PeelTail.size hc,uniform hc,PeelStable.prune,ProfileSquares.asymptotics]
    with N hx hu hp h
  intro D A hs ht V f hv S hS B hb
  let E := PeelTail.exceptional C N A
  let R := (S ∩ V) \ E
  have hi : R ⊆ S ∩ V := sdiff_subset
  have hr := hi.trans inter_subset_left
  have hr' := hi.trans inter_subset_right
  have hn : R ⊆ range N := fun n hn => mem_range.mpr (hs.1 n (hS (hr hn))).2
  obtain ⟨U,hU,hb',hcost⟩ := hp R hn B hb
  have hV := hU.trans hr'
  have hD := (hU.trans hr).trans hS
  refine ⟨U,hU.trans hr,⟨hV,hu D A hs ht U (Or.inl hD)
    (fun _ hn => (mem_sdiff.mp (hU hn)).2),fun _ hn => hv.2.2.1 _ (hV hn)⟩,hb',?_⟩
  have hsub : S ⊆ (R ∪ E) ∪ (D \ V) := by
    intro n hn
    by_cases h' : n ∈ V
    · refine mem_union_left _ ?_
      by_cases he : n ∈ E
      · exact mem_union_right _ he
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hn,h'⟩,he⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hS hn,h'⟩)
  have ha : (S.card:ℝ) ≤ (R.card:ℝ) + E.card + ((D \ V).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le R E) le_rfl))
  linarith only [hcost,ha,hv.2.1,hx D A hs ht,ClassInterval.unit_le h.2.1 h.2.2.1,
    SliceTail.err_le h.2.1 h.2.2.1]

theorem extract {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V f, layer C N D A V f → ∀ S ⊆ D, ∀ b : ℕ,
    ∃ U ⊆ S, inside C N V U ∧ stable N (widthCost C b * base N) U ∧
      many N b U ∧ supported C N U A f ∧ (S.card:ℝ) ≤ U.card + fee C b * scale N := by
  filter_upwards [select hc,near hc,ProfileSquares.asymptotics] with N hsel hn h
  intro D A hs ht V f hv S hS b
  obtain ⟨U,hU,hi,hb,he⟩ := hsel D A hs ht V f hv S hS _
    (mul_nonneg (PeelBranch.positive hc b).le (base_nonneg h.2.1))
  refine ⟨U,hU,hi,hb,hn U hi.2.1 hi.2.2 b hb,
    cells (positives h.2.2.1).1 hv.2.2 hi.1,he.trans_eq ?_⟩
  rw [fee,← base_scale]
  ring

theorem extract_distant {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V f, layer C N D A V f → ∀ S ⊆ D, ∀ k : ℕ,
    ∃ U ⊆ S, inside C N V U ∧ stable N (expense C k * scale N) U ∧
      distant N k U ∧ supported C N U A f ∧
      (S.card:ℝ) ≤ U.card + (30 + 5 * log (log N) * expense C k) * scale N := by
  filter_upwards [select hc,far hc,ProfileSquares.asymptotics] with N hsel hn h
  intro he D A hs ht V f hv S hS k
  obtain ⟨U,hU,hi,hb,ha⟩ := hsel D A hs ht V f hv S hS _
    (mul_nonneg (PeelFans.pos hc k).le (MarkedUniform.scale_nonneg N))
  refine ⟨U,hU,hi,hb,hn he U hi.2.1 hi.2.2 k hb,
    cells (positives h.2.2.1).1 hv.2.2 hi.1,ha.trans_eq ?_⟩
  ring

end
end PeelCore
