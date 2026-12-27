import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
import Gate42
/-! Semilinear subsets of a set of genuine boundaries are finite.
The language used here includes first-order quantifiers and parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace New18.Room.Flow42
open FirstOrder Language Language.presburger
open scoped Pointwise
variable {I : Fence} {J : Label} {s : Set Grid} {A : Set ℕ}

lemma cut_eq (J : Label) :
    cut J = ((![0,1] : Grid) +ᵥ grid J) ∩ ((![1,0] : Grid) +ᵥ (grid J)ᶜ) := by
  ext x
  rw [Set.mem_inter_iff,Set.mem_vadd_set,Set.mem_vadd_set]
  constructor
  · rintro ⟨a,b,u,v⟩
    refine ⟨⟨![x 0,x 1-1],u,?_⟩,⟨![x 0-1,x 1],v,?_⟩⟩ <;>
      funext i <;> fin_cases i <;> simp [vadd_eq_add] <;> omega
  rintro ⟨⟨u,y,l⟩,⟨v,z,r⟩⟩
  have a := congrFun l 0
  have b := congrFun l 1
  have d := congrFun r 0
  have e := congrFun r 1
  simp [vadd_eq_add] at a b d e
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [show x 0=u 0 by omega,show x 1-1=u 1 by omega]
    exact y
  rw [show x 0-1=v 0 by omega,show x 1=v 1 by omega]
  exact z

lemma semi_cut (u : IsSemilinearSet (grid J)) : IsSemilinearSet (cut J) := by
  rw [cut_eq]
  exact (u.vadd _).inter (u.compl.vadd _)

theorem linear_singleton (h : Stable I) (g : Between I J)
    (l : IsLinearSet s) (sub : s ⊆ cut J) : ∃ x, s={x} := by
  obtain ⟨x,P,_,rfl⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp l
  have a : x ∈ x +ᵥ (P : Set Grid) :=
    Set.mem_vadd_set.mpr ⟨0,P.zero_mem,by rw [vadd_eq_add,add_zero]⟩
  refine ⟨x,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr a)⟩
  intro y e
  obtain ⟨d,f,rfl⟩ := Set.mem_vadd_set.mp e
  have v : d=0 := by
    funext i
    by_contra w
    apply no_stride h g (sub a) (d:=d) (i:=i) (Nat.pos_of_ne_zero w)
    exact sub (Set.mem_vadd_set.mpr ⟨_,P.nsmul_mem f _,rfl⟩)
  rw [v,vadd_eq_add,add_zero]
  exact Set.mem_singleton _

theorem finite_subset (h : Stable I) (g : Between I J)
    (u : IsSemilinearSet s) (sub : s ⊆ cut J) : s.Finite := by
  obtain ⟨S,f,l,rfl⟩ := u
  apply f.sUnion
  intro t a
  obtain ⟨x,rfl⟩ := linear_singleton h g (l _ a) ((Set.subset_sUnion_of_mem a).trans sub)
  exact Set.finite_singleton x

theorem finite_cut (h : Stable I) (g : Between I J)
    (d : A.Definable presburger (grid J)) : (cut J).Finite :=
  finite_subset h g (semi_cut (definable_iff_isSemilinearSet.mp d)) (Set.Subset.refl _)

end New18.Room.Flow42
#print axioms New18.Room.Flow42.linear_singleton
#print axioms New18.Room.Flow42.finite_subset
#print axioms New18.Room.Flow42.finite_cut
