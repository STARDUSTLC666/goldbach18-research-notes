import GoldbachCensusRows

/-!
# The least cost of screens using only principal characters
-/

namespace CensusScreen
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open CensusRows WholeEnergy EchoCap

def limited (C : ℝ) (N : ℕ) (U : Finset ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ sqrt N → (badSet q U).card ≤ cap C N

def clean (N : ℕ) (U : Finset ℕ) : Prop :=
  U ⊆ columns N ∧ ∀ x ∈ U, ∀ y ∈ U, x+y ≠ N

variable {C : ℝ} {N : ℕ} {A D Q : Finset ℕ}

theorem admitted (C : ℝ) (N : ℕ) : allowed N (screens C N) := by
  intro p hp
  have h := (mem_primes (sqrt_nonneg _)).mp (mem_filter.mp hp).1
  exact ⟨h.2.pos,h.1⟩

theorem certificate (hs : Shape N D A) (ht : Tests C N D A) (hq : allowed N Q) :
    D.card ≤ price C N Q := by
  have hh (q : ℕ) (h : q ∈ Q) : (badSet q A).card ≤ q.primeFactors.card + cap C N := by
    have hv := surcharge hs ht (hq q h).1 (hq q h).2
    have hc : tolerance C N < (cap C N:ℝ)+1 := Nat.lt_floor_add_one _
    apply Nat.lt_succ_iff.mp
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith only [hv,hc]
  rw [hs.2.2.1]
  exact (slot_bound hs Q).trans (Nat.add_le_add le_rfl (sum_le_sum hh))

theorem lower (ha : clean N A) (ht : limited C N A) (hq : allowed N Q) :
    A.card ≤ price C N Q := by
  have hi : A ⊆ (A ∩ candidates N Q) ∪ Q.biUnion (fun q => badSet q A) := by
    intro x hx
    by_cases hu : ∀ q ∈ Q, x.Coprime q
    · obtain ⟨hm,hp⟩ := mem_filter.mp (ha.1 hx)
      exact mem_union_left _ (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨hm,hp,ha.2 _ hx _ hx,hu⟩⟩)
    push Not at hu
    obtain ⟨q,hq,hn⟩ := hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hx,hn⟩⟩)
  have he : (A ∩ candidates N Q).card ≤ (slots N Q).card := by
    apply card_le_card_of_injOn (key N)
    · exact fun x hx => mem_image.mpr ⟨x,(mem_inter.mp hx).2,rfl⟩
    intro x hx y hy h
    have h₁ := (mem_Ioo.mp (mem_filter.mp (ha.1 (mem_inter.mp hx).1)).1).2
    have h₂ := (mem_Ioo.mp (mem_filter.mp (ha.1 (mem_inter.mp hy).1)).1).2
    have hn := ha.2 x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    unfold key at h
    omega
  refine (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add he (card_biUnion_le.trans (sum_le_sum ?_))))
  intro q h
  exact (ht q (hq q h).1 (hq q h).2).trans (Nat.le_add_left _ _)

theorem upper (C : ℝ) (N : ℕ) :
    price C N (screens C N) ≤ budget C N + (screens C N).card := by
  let F := factors N
  let Q := screens C N
  let S := candidates N Q
  have hq : Q ⊆ F := filter_subset _ _
  have hs : S ⊆ columns N := by
    intro x hx
    obtain ⟨ha,hp,_⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,hp⟩
  have hn : ∀ x ∈ S, x.minFac ∈ F \ Q := by
    intro x hx
    refine mem_sdiff.mpr ⟨in_range (hs hx),?_⟩
    intro h
    have hp := (mem_primes (sqrt_nonneg _)).mp (in_range (hs hx))
    exact hp.2.coprime_iff_not_dvd.mp ((mem_filter.mp hx).2.2.2 _ h).symm (Nat.minFac_dvd x)
  let f := fun p => min (cap C N) (row (columns N) p).card
  have hu : (slots N Q).card ≤ ∑ p ∈ F \ Q, f p := by
    refine card_image_le.trans ?_
    have hv : (∑ p ∈ F \ Q, (row S p).card) = S.card := by
      unfold row
      rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hn]
    rw [← hv]
    refine sum_le_sum fun p hp => ?_
    have hb : (row (columns N) p).card ≤ cap C N := le_of_not_gt fun h =>
      (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    exact (card_le_card (CensusRows.mono hs p)).trans (min_eq_right hb).symm.le
  have hc : (∑ p ∈ Q, (p.primeFactors.card + cap C N)) = Q.card + ∑ p ∈ Q, f p := by
    rw [sum_add_distrib]
    congr 1
    · exact (sum_congr rfl fun p hp => show p.primeFactors.card = 1 by
        rw [((mem_primes (sqrt_nonneg _)).mp (hq hp)).2.primeFactors,card_singleton]).trans
        (by simp)
    exact sum_congr rfl fun _ hp => (min_eq_left (mem_filter.mp hp).2.le).symm
  change (slots N Q).card + (∑ p ∈ Q, (p.primeFactors.card + cap C N)) ≤ (∑ p ∈ F, f p) + Q.card
  rw [hc]
  have ht := sum_sdiff hq (f:=f)
  omega

end
end CensusScreen
