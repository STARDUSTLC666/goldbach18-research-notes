import GoldbachMaskStrong

/-!
# A two-sided pruning procedure and its monotone witnesses
-/

namespace PeelLoop
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open BranchPacking BranchPrune FreeRich MaskCells PeelRows

def choices (N : ℕ) (S T : Finset ℕ) (p n : ℕ) :=
  (nextPrimes N S p n).filter fun q =>
    ∀ u : ℕ, ¬q ∣ u → quota N p q < 2*((cell T p n q u).card:ℝ)

def pass (N b : ℕ) (S T : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ AvoidScale.primes N, b < (choices N S T p n).card

abbrev State := Finset ℕ × Finset ℕ

def closed (N b : ℕ) (X : State) := ∀ n ∈ X.1 ∪ X.2, pass N b X.1 X.2 n

def step (N b : ℕ) (X : State) : State :=
  (X.1.filter (pass N b X.1 X.2), X.2.filter (pass N b X.1 X.2))

def run (N b i : ℕ) (X : State) : State := (step N b)^[i] X

theorem cells {S T : Finset ℕ} (h : S ⊆ T) (p n q u : ℕ) :
    cell S p n q u ⊆ cell T p n q u := filter_subset_filter _ (filter_subset_filter _ h)

theorem mono {N b n : ℕ} {S T S' T' : Finset ℕ} (hs : S ⊆ S') (ht : T ⊆ T')
    (h : pass N b S T n) : pass N b S' T' n := by
  intro p hp
  refine (h p hp).trans_le (card_le_card ?_)
  intro q hq
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hq,hne,hodd,hf⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hne,hodd,?_⟩,?_⟩
  · exact fun u hu => (hf u hu).trans_le
      (Nat.cast_le.mpr (card_le_card (cells hs p n q u)))
  exact fun u hu => (hq' u hu).trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (cells ht p n q u))) (by norm_num))

theorem shelter {C : ℝ} {N b : ℕ} {D A V U : Finset ℕ} {J : Marks}
    {f : SparseFamily.Round → ℕ → ℕ} (hsub : AvoidScale.primes N ⊆ BranchTable.primes N)
    (h : MaskStrong.result C N b D A V f U J) : closed N b (U,pool C N A J) := by
  obtain ⟨⟨_,_,_,_,hv,_,_,hjoint⟩,hf⟩ := h
  intro n hn p hp
  have hmark : (p,n % p) ∉ J := by
    rcases mem_union.mp hn with hn|hn
    · exact (retained.mp (hv.1 hn)).2 p hp
    exact (retained.mp hn).2 p hp
  refine (hf p hp n hmark).trans_le (card_le_card ?_)
  intro q hq
  have ha := (mem_filter.mp hq).2.2.2
  refine mem_filter.mpr ⟨hq,?_⟩
  intro u hu
  have h₁ := (ha u hu).trans_le (Nat.cast_le.mpr (card_le_card (cells hv.1 p n q u)))
  exact h₁.trans (hjoint p (hsub hp) n q hq u hu)

theorem persists {N b : ℕ} {X Y : State} (hx : X.1 ⊆ Y.1) (hy : X.2 ⊆ Y.2)
    (hc : closed N b X) (i : ℕ) : X.1 ⊆ (run N b i Y).1 ∧ X.2 ⊆ (run N b i Y).2 := by
  induction i with
  | zero => exact ⟨hx,hy⟩
  | succ i ih =>
    have he : run N b (i+1) Y = step N b (run N b i Y) :=
      Function.iterate_succ_apply' _ _ _
    rw [he]
    exact ⟨fun _ hn => mem_filter.mpr ⟨ih.1 hn,mono ih.1 ih.2 (hc _ (mem_union_left _ hn))⟩,
      fun _ hn => mem_filter.mpr ⟨ih.2 hn,mono ih.1 ih.2 (hc _ (mem_union_right _ hn))⟩⟩

end
end PeelLoop
