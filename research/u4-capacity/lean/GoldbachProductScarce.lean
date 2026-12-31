import GoldbachProductPair

/-!
# Choosing the cheaper side separately in each scarce nonzero class
-/

namespace ProductScarce
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open FreeRich ProductHits PeelRows ProductPair AvoidRows

def size (T : Finset ℕ) (v : ℕ × ℕ) : ℝ := (FreeCoverage.row v.1 T v.2).card

def scarce (N k : ℕ) (X Y : Finset ℕ) (p : ℕ) :=
  (range p).filter fun r => r ≠ 0 ∧
    (k:ℝ) * min (size X (p,r)) (size Y (p,r)) ≤ demand N p

def marked (B : Finset ℕ) (R : Table) : Marks :=
  B.biUnion (fun p => (R p).image (fun r => (p,r)))

theorem total (N : ℕ) (X : Finset ℕ) (J : Marks) :
    ((hits N X J).card:ℝ) ≤ ∑ v ∈ J, size X v := by
  let f := fun v : ℕ × ℕ => FreeCoverage.row v.1 X v.2
  have hi : hits N X J ⊆ J.biUnion f := by
    intro n hn
    obtain ⟨hn,p,_,hv⟩ := hits_iff.mp hn
    exact mem_biUnion.mpr ⟨(p,n % p),hv,mem_filter.mpr ⟨hn,rfl⟩⟩
  unfold size
  exact_mod_cast (card_le_card hi).trans (card_biUnion_le (s:=J) (t:=f))

theorem assign (N : ℕ) (X Y : Finset ℕ) (M : Marks) :
    ∃ J K : Marks, J ∪ K = M ∧
      ((hits N X J).card:ℝ) + ((hits N Y K).card:ℝ) ≤ ∑ v ∈ M, min (size X v) (size Y v) := by
  let J := M.filter fun v => size X v ≤ size Y v
  have hj : J ⊆ M := filter_subset _ _
  refine ⟨J,M \ J,union_sdiff_of_subset hj,?_⟩
  refine (add_le_add (total N X J) (total N Y (M \ J))).trans_eq ?_
  rw [← sum_sdiff hj,add_comm (∑ v ∈ J, size X v)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun v hv => ?_) (sum_congr rfl fun v hv => ?_)
  · have hh := Finset.mem_sdiff.mp hv
    have h : ¬size X v ≤ size Y v := fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
    exact (min_eq_right (lt_of_not_ge h).le).symm
  exact (min_eq_left (mem_filter.mp hv).2).symm

theorem pay {N k : ℕ} {X Y B : Finset ℕ} {R : Table}
    (hk : 1 ≤ k) (hr : ∀ p ∈ B, R p ⊆ scarce N k X Y p ∧ (R p).card = k) :
    ∑ v ∈ marked B R, min (size X v) (size Y v) ≤ ∑ p ∈ B, demand N p := by
  let f := fun v => min (size X v) (size Y v)
  let V := fun p => (R p).image fun r => (p,r)
  have hd : (B : Set ℕ).PairwiseDisjoint V := by
    intro p _ q _ hne
    refine Finset.disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    obtain ⟨s,_,he⟩ := mem_image.mp hw
    exact hne (congrArg Prod.fst he.symm)
  change (∑ v ∈ B.biUnion V, f v) ≤ _
  rw [sum_biUnion hd]
  refine sum_le_sum fun p hp => ?_
  have hgt : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hh (r : ℕ) (h : r ∈ R p) : (k:ℝ)*f (p,r) ≤ demand N p :=
    (mem_filter.mp ((hr p hp).1 h)).2.2
  unfold V
  rw [sum_image (fun a _ b _ h => congrArg Prod.snd h)]
  apply le_of_mul_le_mul_left _ hgt
  rw [mul_sum]
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,(hr p hp).2]

end
end ProductScarce
