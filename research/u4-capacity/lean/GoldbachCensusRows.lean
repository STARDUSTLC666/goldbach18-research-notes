import GoldbachEchoMaximum

/-!
# Finite row counts and a screening price
-/

namespace CensusRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanFactor FanLoad

def columns (N : ℕ) := (Ioo 1 N).filter (fun n => ¬ n.Prime)
def factors (N : ℕ) := primes (sqrt N)
def row (U : Finset ℕ) (p : ℕ) := U.filter fun n => n.minFac = p
def cap (C : ℝ) (N : ℕ) := ⌊tolerance C N⌋₊
def roomIn (C : ℝ) (N : ℕ) (U : Finset ℕ) :=
  ∑ p ∈ factors N, min (cap C N) (row U p).card
def budget (C : ℝ) (N : ℕ) := roomIn C N (columns N)
def screens (C : ℝ) (N : ℕ) :=
  (factors N).filter fun p => cap C N < (row (columns N) p).card

def price (C : ℝ) (N : ℕ) (Q : Finset ℕ) : ℕ :=
  (EchoCap.slots N Q).card + ∑ q ∈ Q, (q.primeFactors.card + cap C N)
def allowed (N : ℕ) (Q : Finset ℕ) := ∀ q ∈ Q, 0 < q ∧ (q:ℝ) ≤ sqrt N

variable {N p : ℕ} {C : ℝ} {U V D A : Finset ℕ}

theorem in_range {x : ℕ} (hx : x ∈ columns N) : x.minFac ∈ factors N := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hm
  exact (mem_primes (sqrt_nonneg _)).mpr ⟨Real.le_sqrt_of_sq_le
    (by exact_mod_cast (Nat.minFac_sq_le_self (by omega) hp).trans hu.le),
    Nat.minFac_prime (by omega)⟩

theorem subset (hs : Shape N D A) : A ⊆ columns N := by
  intro x hx
  obtain ⟨hl,hu,hp⟩ := hs.2.1 x hx
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,hu⟩,hp⟩

theorem maps (h : U ⊆ columns N) : ∑ p ∈ factors N, (row U p).card = U.card := by
  unfold row
  rw [sum_card_fiberwise_eq_card_filter]
  exact congrArg Finset.card (filter_true_of_mem (fun _ hx => in_range (h hx)))

theorem mono (h : U ⊆ V) (p : ℕ) : row U p ⊆ row V p :=
  filter_subset_filter _ h

theorem remove (h : U ⊆ columns N) (S : Finset ℕ) :
    roomIn C N U ≤ roomIn C N (U \ S) + S.card := by
  let W := U ∩ S
  have hw : W ⊆ columns N := inter_subset_left.trans h
  refine le_trans ?_ (Nat.add_le_add_left (card_le_card (show W ⊆ S from inter_subset_right)) _)
  rw [← maps hw,roomIn,roomIn,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have hu : row U p ⊆ row (U \ S) p ∪ row W p := by
    intro x hx
    obtain ⟨hu,he⟩ := mem_filter.mp hx
    by_cases hs : x ∈ S
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hu,hs⟩,he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,hs⟩,he⟩)
  have ht := (card_le_card hu).trans (card_union_le _ _)
  omega

theorem ceiling (hs : Shape N D A) (ht : Pass C N D A) (hp : p ∈ factors N) :
    (row A p).card ≤ cap C N + 1 := by
  obtain ⟨hle,hpr⟩ := (mem_primes (sqrt_nonneg _)).mp hp
  have hh := FanLoad.small hs ht (Subset.refl A) hpr hle
  change ((row A p).card:ℝ) ≤ tolerance C N + 1 at hh
  exact Nat.lt_succ_iff.mp (Nat.cast_lt (α:=ℝ) |>.mp (by
    push_cast
    have hu : tolerance C N < (cap C N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hu]))

theorem cardinal (hs : Shape N D A) (ht : Pass C N D A) :
    D.card ≤ budget C N + (factors N).card := by
  rw [hs.2.2.1,← maps (subset hs),budget,roomIn]
  rw [show (factors N).card = ∑ _p ∈ factors N, (1:ℕ) by simp]
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have h₁ := ceiling hs ht hp
  have h₂ := card_le_card (mono (subset hs) p)
  omega

end
end CensusRows
