import GoldbachOverlap

/-!
# A second list may depend on the first divisor

An addition whose complement is prime can contribute at most one
exception for a given divisor m greater than one.
-/

namespace NeighborRows
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable
open scoped Classical
noncomputable section

def miss (N m : ℕ) (Q A : Finset ℕ) := (atMod N m A).filter fun a =>
  ¬ (N-a).Prime ∧ ¬ ∃ r ∈ Q, r ∣ N-a

def loss (N : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) (A : Finset ℕ) :=
  ∑ m ∈ P, ((miss N m (R m) A).card:ℝ)

def price (P : Finset ℕ) (R : ℕ → Finset ℕ) :=
  ∑ m ∈ P, ∑ r ∈ R m, (1:ℝ) / ((Nat.lcm m r).totient:ℝ)

def ok (N : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) :=
  ∀ m ∈ P, 2 ≤ m ∧ m ≤ level N ∧ ∀ r ∈ R m, Nat.lcm m r ∈ rows N

def excess (N : ℕ) (P : Finset ℕ) (D A : Finset ℕ) :=
  (free N D A) \ TagCover.tagged N P (free N D A)

theorem count {N m : ℕ} {V A : Finset ℕ} (hm : 2 ≤ m) (h : V ⊆ A)
    (ha : ∀ a ∈ A, a < N) (Q : Finset ℕ) :
    ReflectedCounts.size N m V ≤ (miss N m Q A).card + (1:ℝ) +
      ∑ r ∈ Q, ReflectedCounts.size N (Nat.lcm m r) V := by
  have sub : atMod N m V ⊆ (miss N m Q A ∪ {N-m}) ∪
      Q.biUnion (fun r => atMod N (Nat.lcm m r) V) := by
    intro a h'
    have hv : a ∈ V := (mem_filter.mp h').1
    have hl := ha a (h hv)
    have hd := ((mem_at hl.le).mp h').2
    by_cases hp : (N-a).Prime
    · have he := (hp.eq_one_or_self_of_dvd m hd).resolve_left (by omega)
      exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr (by omega)))
    by_cases ht : ∃ r ∈ Q, r ∣ N-a
    · obtain ⟨r,hr,hg⟩ := ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,(mem_at hl.le).mpr
        ⟨hv,Nat.lcm_dvd hd hg⟩⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨(mem_at hl.le).mpr ⟨h hv,hd⟩,hp,ht⟩))
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  rw [card_singleton] at hc
  unfold ReflectedCounts.size
  exact_mod_cast hc

theorem uncovered {N : ℕ} {P D A : Finset ℕ} (hp : P ⊆ rows N) :
    (D.card:ℝ) ≤ (active N D A).card + ((excess N P D A).card:ℝ) +
      mass N (mask P ones) D := by
  let U := TagCover.tagged N P (free N D A)
  have hu : U ⊆ free N D A := filter_subset _ _
  have hsub : U ⊆ D := hu.trans sdiff_subset
  have hc : TagCover.covers N P U := fun _ h => (mem_filter.mp h).2
  have hh : (D.card:ℝ) = (active N D A).card + ((excess N P D A).card:ℝ) + U.card := by
    have h₁ : (free N D A).card + (active N D A).card = D.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have h₂ : (excess N P D A).card + U.card = (free N D A).card := card_sdiff_add_card_eq_card hu
    exact_mod_cast (show D.card = (active N D A).card + (excess N P D A).card + U.card by omega)
  rw [hh]
  refine add_le_add le_rfl ?_
  have hU := FractionalCover.complete (CrossCover.full hp (covered hc))
  exact hU.symm.le.trans (sum_le_sum_of_subset_of_nonneg hsub (by
    intro n _ _
    refine le_min zero_le_one (sum_nonneg ?_)
    intro m _
    unfold mask ones
    split_ifs <;> norm_num))

theorem score_bound {N : ℕ} {A V P : Finset ℕ} {R : ℕ → Finset ℕ} {B : ℝ}
    (h : V ⊆ A) (ha : ∀ a ∈ A, a < N) (hp : ok N P R) (hs : P ⊆ rows N)
    (hb : ∀ q ∈ rows N, (q.totient:ℝ)*ReflectedCounts.size N q V ≤ B) :
    score N (mask P ones) V ≤ loss N P R A + P.card + price P R * B := by
  unfold score mask loss price ones
  simp only [ite_mul,zero_mul,one_mul]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_mul]
  rw [show (P.card:ℝ) = ∑ _m ∈ P, (1:ℝ) by simp,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun m hm => (count (hp m hm).1 h ha (R m)).trans (add_le_add le_rfl ?_)
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  have hh := (hp m hm).2.2 r hr
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (mem_Icc.mp hh).1)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ht,mul_comm]
  exact hb _ hh

end
end NeighborRows
