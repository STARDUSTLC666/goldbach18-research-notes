import GoldbachPrismCover

/-!
# Selecting one integer that captures the large divisor sums
-/

namespace EchoSelect
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

def modulus (J : Finset ℕ) := ∏ t ∈ J, t
def used (Q m : ℕ) := (Icc 1 Q).filter fun d => d ∣ m
def rest (m t : ℕ) := t.divisors.filter fun d => ¬d ∣ m

variable {Q m t : ℕ} {J : Finset ℕ}

theorem subset (ht : t ∈ Icc 1 Q) : rest m t ⊆ Icc 1 Q := by
  intro d hd
  have hh := (mem_filter.mp hd).1
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hh,
    (Nat.le_of_dvd (mem_Icc.mp ht).1 (Nat.mem_divisors.mp hh).1).trans (mem_Icc.mp ht).2⟩

theorem extend (ht : t ∈ Icc 1 Q) (hn : t ∉ J) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d) :
    (∑ d ∈ used Q (modulus J), w d) + ∑ d ∈ rest (modulus J) t, w d ≤
      ∑ d ∈ used Q (modulus (insert t J)), w d := by
  have hh : Disjoint (used Q (modulus J)) (rest (modulus J) t) :=
    disjoint_left.mpr fun _ hd he => (mem_filter.mp he).2 (mem_filter.mp hd).2
  have he : modulus (insert t J) = t*modulus J := by simp only [modulus,prod_insert hn]
  rw [← sum_union hh,he]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun d _ _ => hw d)
  intro d hd
  rcases mem_union.mp hd with h|h
  · obtain ⟨hu,hv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hu,dvd_mul_of_dvd_right hv _⟩
  exact mem_filter.mpr ⟨subset ht h,dvd_mul_of_dvd_left
    (Nat.mem_divisors.mp (mem_filter.mp h).1).1 _⟩

theorem choose (Q : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    {e : ℝ} (he : 0 < e) :
    ∃ J ⊆ Icc 1 Q, (J.card:ℝ)*e ≤ ∑ d ∈ Icc 1 Q, w d ∧
      ∀ t ∈ Icc 1 Q, ∑ d ∈ rest (modulus J) t, w d < e := by
  let W := (Icc 1 Q).powerset.filter fun S =>
    (S.card:ℝ)*e ≤ ∑ d ∈ used Q (modulus S), w d
  have h₀ : ∅ ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
    rw [card_empty,Nat.cast_zero,zero_mul]
    exact sum_nonneg fun _ _ => hw _
  obtain ⟨J,hj,hmax⟩ := exists_max_image W Finset.card ⟨∅,h₀⟩
  obtain ⟨hj,hcost⟩ := mem_filter.mp hj
  have hJ := mem_powerset.mp hj
  refine ⟨J,hJ,hcost.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => hw _)),?_⟩
  intro t ht
  by_contra! h
  have hn : t ∉ J := by
    intro hm
    have hd : t ∣ modulus J := dvd_prod_of_mem id hm
    have hz : rest (modulus J) t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact hy ((Nat.mem_divisors.mp hx).1.trans hd)
    rw [hz,sum_empty] at h
    exact he.not_ge h
  have h' : insert t J ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht hJ),?_⟩
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (add_le_add hcost h).trans (extend ht hn w hw)
  have hv := hmax _ h'
  rw [card_insert_of_notMem hn] at hv
  omega

theorem limits (hJ : J ⊆ Icc 1 Q) :
    1 ≤ modulus J ∧ modulus J ≤ Q^J.card := by
  have hp : 0 < ∏ t ∈ J, t := Finset.prod_pos fun _ h => (mem_Icc.mp (hJ h)).1
  refine ⟨hp,?_⟩
  calc
    modulus J ≤ ∏ _t ∈ J, Q := Finset.prod_le_prod (fun _ h => (mem_Icc.mp (hJ h)).2)
    _ = _ := prod_const _

end
end EchoSelect
