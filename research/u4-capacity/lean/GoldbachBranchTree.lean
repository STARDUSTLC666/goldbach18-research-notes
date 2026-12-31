import GoldbachBranchPrune

/-!
# Complete residue systems with many quantitative extensions in every row
-/

namespace BranchTree
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BranchTable BranchPrune FreeCoverage FreeRich EulerBounds MaskCapacity
  RowIncidence PairedAsymptotic ClassParameters
open MarkedUniform (levelZ)

def roots (N k b : ℕ) (S : Finset ℕ) :=
  FreeComplete.window N k fun p => abundant (demand N) S p ∧ BranchPrune.branches N b S p

def price (C : ℝ) (b : ℕ) := FreeMain.coeff C * (2*2^(b+2)) + 404
def constant (C : ℝ) (k b : ℕ) := FreeRich.bound C k + price C b

theorem positive {C : ℝ} (hc : 0 ≤ C) (k b : ℕ) : 0 < constant C k b := by
  have := FreeRich.bound_pos hc k
  have := FreeMain.coeff_pos hc
  unfold constant price
  positivity

theorem remove {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ S : Finset ℕ, S ⊆ D ∨ S ⊆ A → rough (levelZ N) S → ∀ b : ℕ,
      ∃ U ⊆ S, (S.card:ℝ) ≤ U.card + price C b * scale N ∧
        ∀ p ∈ primes N, full U p → BranchPrune.branches N b S p := by
  filter_upwards [BranchPrune.choose_row,BranchPrice.harmonic,fee_total,
    RowUniform.sharp hc,ClassParameters.levels] with N hw hh hf hu hv
  intro D A hs ht S hS hr b
  choose! V T hv' using hw b S
  have hsub : primes N ⊆ mods N := fun p hp =>
    BranchTable.subset hv.1 hv.2.1 (mem_insert_of_mem hp)
  have hrows : RowUniform.in_rows N (primes N) S T := by
    intro p hp
    have h₁ := (hv' p hp).1
    refine ⟨h₁,?_⟩
    obtain ⟨_,_,hrow⟩ := h₁
    exact fun n hn => hr n (mem_filter.mp (hrow hn)).1
  have hcost := BranchPrice.price_sum hh (fun p => charged N p (T p))
    (by positivity : (0:ℝ) ≤ 2^(b+2)) (fun p hp => (hv' p hp).2.1)
  have h₁ := hu D A hs ht S hS _ hsub T hrows _ hcost
  let W := (primes N).biUnion V
  have h₂ : (W.card:ℝ) ≤ ∑ p ∈ primes N, ((V p).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=primes N) (t:=V))
  have h₃ := h₂.trans (sum_le_sum fun p hp => (hv' p hp).2.2.1)
  rw [sum_add_distrib] at h₃
  have h₄ : (W.card:ℝ) ≤ price C b * scale N := by
    unfold price
    linarith only [h₁,h₃,hf]
  refine ⟨S \ W,sdiff_subset,?_,?_⟩
  · have hinc : S ⊆ (S \ W) ∪ W := by grind
    have hc' := (card_le_card hinc).trans (card_union_le _ _)
    refine le_trans ?_ (add_le_add (le_refl _) h₄)
    exact_mod_cast hc'
  · intro p hp hfull
    by_contra hno
    apply (hv' p hp).2.2.2 hno
    intro y hy
    obtain ⟨n,hn,he⟩ := hfull y hy
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hn
    exact ⟨n,mem_sdiff.mpr ⟨h₁,fun h' => h₂ (mem_biUnion.mpr ⟨p,hp,h'⟩)⟩,he⟩

theorem in_window {N k p : ℕ} (P : ℕ → Prop) (hp : p ∈ primes N)
    (hl : (log N)^(k+1) < p) (hd : ¬p ∣ N) (h : P p) :
    p ∈ FreeComplete.window N k P := mem_filter.mpr ⟨hp,hl,hd,h⟩

theorem nested {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ S ⊆ D, rough (levelZ N) S → ∀ k b : ℕ, constant C k b * scale N < S.card →
        (log N)^k < ((roots N k b S).card:ℝ) := by
  filter_upwards [remove hc,FreeRich.many hc,FreeRich.budget,eventually_ge_atTop 1]
    with N hr h hb hn
  intro he D A hs ht S hS hv k b hm
  obtain ⟨U,hu,h₁,h₂⟩ := hr D A hs ht S (Or.inl hS) hv b
  have hh : FreeRich.bound C k * scale N < U.card := by
    unfold constant at hm
    linarith only [hm,h₁]
  have hsub : rich N k U ⊆ roots N k b S := by
    intro p hp
    obtain ⟨hp,hl,hd,ha⟩ := mem_filter.mp hp
    have h₃ : full U p := by
      intro y hy
      have h₄ := (hb.1 p (PrimeWindow.nested (FreeComplete.cutoff_le hn) hp)).trans_lt
        (ha y hy)
      obtain ⟨n,hn⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp h₄)
      exact ⟨n,mem_filter.mp hn⟩
    refine in_window _ hp hl hd ⟨?_,h₂ p hp h₃⟩
    intro y hy
    exact (ha y hy).trans_le (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
  exact (h he D A hs ht U (hu.trans hS) k hh).trans_le (Nat.cast_le.mpr (card_le_card hsub))

end
end BranchTree
