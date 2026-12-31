import GoldbachSparseCells

/-!
# The common domain, the matched tree and the threshold for every subset
-/

namespace BranchPacking
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open SparseRounds SparseFamily SparseBalanced SparseCells FreeCoverage FreeThreshold
  BranchTable BranchPrune BranchTree FreeRich PairedAsymptotic
open MarkedUniform (levelZ)

def layer (C : ℝ) (N : ℕ) (D A V : Finset ℕ) (f : Round → ℕ → ℕ) : Prop :=
  V ⊆ D ∧ ((D \ V).card:ℝ) ≤ 26*scale N ∧ regular C N V A f

theorem supply {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ V f, layer C N D A V f := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [SparseRounds.simultaneous hc,SparseBalanced.small hc,
    ClassParameters.levels,ProfileSquares.asymptotics,hg.eventually (eventually_ge_atTop 2)]
    with N hm hb hv h hl
  intro D A hs ht
  obtain ⟨W,hw,h₁,f,hf⟩ := hm D A hs ht
  let V := above N W \ blockedSet C N A
  have hsub : V ⊆ above N W := sdiff_subset
  have hvw : V ⊆ W := hsub.trans (filter_subset _ _)
  have hd := hvw.trans hw
  refine ⟨V,f,hd,?_,?_⟩
  · have h₂ := hb D A hs ht
    have h₃ := FreeThreshold.discard (N:=N) (S:=W) (fun n hn => (hs.1 n (hw hn)).1)
    have h₄ := FreeThreshold.small_part h.1 h.2.1 h.2.2.1 hv.1 hv.2.1 hv.2.2.1
    have h₅ : ((D \ W).card:ℝ) + W.card = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hw
    have h₆ : ((D \ V).card:ℝ) + V.card = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hd
    have hu : above N W ⊆ V ∪ blockedSet C N A := by unfold V; grind
    have h₇ : ((above N W).card:ℝ) ≤ V.card + ((blockedSet C N A).card:ℝ) := by
      exact_mod_cast (card_le_card hu).trans (card_union_le _ _)
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,SliceTail.err_le h.2.1 h.2.2.1,
      ClassInterval.unit_le h.2.1 h.2.2.1]
  · refine SparseCells.make hs hd ?_ (fun _ hn => (mem_sdiff.mp hn).2) ?_
      hl h.2.2.1 (BranchTable.size hv.1 hv.2.1)
    · exact fun n hn => FreeThreshold.avoids (fun n hn => (hs.1 n (hw hn)).1) n (hsub hn)
    · exact ⟨fun i hi => ⟨(hf.1 i hi).1.mono (fun _ hn => hvw hn),
        fun d hd => (hf.1 i hi).2 d (hvw hd)⟩,fun d hd => hf.2 d (hvw hd)⟩

def cell (S : Finset ℕ) (p y q z : ℕ) := population (population S p y) q z

def supported (C : ℝ) (N : ℕ) (S A : Finset ℕ) (f : Round → ℕ → ℕ) : Prop :=
  ∀ p ∈ primes N, ∀ y : ℕ, ∀ q ∈ nextPrimes N S p y, ∀ z : ℕ, ¬ q ∣ z →
    ((cell S p y q z).card:ℝ) <
      2*(((cell S p y q z).filter (strong C N A f (p*q))).card:ℝ)

theorem cells {C : ℝ} {N : ℕ} {V A S : Finset ℕ} {f : Round → ℕ → ℕ}
    (hx : 1 ≤ level N) (hr : regular C N V A f) (hS : S ⊆ V) :
    supported C N S A f := by
  intro p hp y q hq z hz
  obtain ⟨hq,hne,_,ha⟩ := mem_filter.mp hq
  have hcop := (Nat.coprime_primes (prime hp) (prime hq)).mpr hne.symm
  refine plenty hx hr hp hq ?_ ?_ (ha z hz)
  · exact fun _ hn => hS (mem_filter.mp (mem_filter.mp hn).1).1
  · intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨(mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm,hi'.trans hj'.symm⟩

def threshold (C : ℝ) (k b : ℕ) := BranchTree.constant C k b + 26

theorem large {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V f, layer C N D A V f → ∀ U ⊆ D, ∀ k b : ℕ, threshold C k b * scale N < U.card →
      (log N)^k < ((roots N k b (U ∩ V)).card:ℝ) ∧ supported C N (U ∩ V) A f := by
  filter_upwards [BranchTree.nested hc,ProfileSquares.asymptotics] with N hn h
  intro he D A hs ht V f hv U hu k b hh
  have h₁ : U ⊆ (U ∩ V) ∪ (D \ V) := by
    intro n h
    by_cases h' : n ∈ V
    · exact mem_union_left _ (mem_inter.mpr ⟨h,h'⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hu h,h'⟩)
  have h₂ : (U.card:ℝ) ≤ (U ∩ V).card + ((D \ V).card:ℝ) := by
    exact_mod_cast (card_le_card h₁).trans (card_union_le _ _)
  have h₃ : BranchTree.constant C k b * scale N < (U ∩ V).card := by
    unfold threshold at hh
    linarith only [hh,h₂,hv.2.1]
  have hrough : rough (levelZ N) (U ∩ V) := fun n h => hv.2.2.1 n (mem_inter.mp h).2
  exact ⟨hn he D A hs ht _ (inter_subset_left.trans hu) hrough k b h₃,
    cells (positives h.2.2.1).1 hv.2.2 inter_subset_right⟩

end
end BranchPacking
