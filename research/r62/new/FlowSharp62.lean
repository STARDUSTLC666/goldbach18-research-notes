import FlowSparse62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


namespace Sparse
open Finset
variable {S : Finset ℕ}

/-- A certificate recognises the reference word on actual trajectories.
No assumption that the full word actually occurs is made. -/
def Sufficient (S : Finset ℕ) :=
  ∀ c t, (∀ i ∈ S, ok c t i) → Half c t

def Blocks (S : Finset ℕ) :=
  0 ∈ S ∧ 31 ∈ S ∧ (∃ i ∈ S, 1 ≤ i ∧ i≤2) ∧ ∃ j ∈ S, 3≤j ∧ j≤30

theorem must (h : Sufficient S) (r : S ⊆ range 32) : Blocks S := by
  obtain ⟨f,g,a,b⟩ := Sparse.mismatch
  refine ⟨?_,?_,?_,?_⟩
  · by_contra e
    apply f
    apply (Sparse.agreeOn.mp (h 0 60 ?_)) 0 (by decide)
    intro i hi
    exact witness0 i (List.mem_range.mpr (mem_range.mp (r hi))) (fun v => e (v ▸ hi))
  · by_contra e
    apply g
    apply (Sparse.agreeOn.mp (h (-1) 21 ?_)) 31 (by decide)
    intro i hi
    exact witness31 i (List.mem_range.mpr (mem_range.mp (r hi))) (fun v => e (v ▸ hi))
  · by_contra! e
    apply a
    apply (Sparse.agreeOn.mp (h 12 136 ?_)) 1 (by decide)
    intro i hi
    exact witnessMid i (List.mem_range.mpr (mem_range.mp (r hi)))
      (by have := e i hi;omega)
  by_contra! e
  apply b
  apply (Sparse.agreeOn.mp (h 1 9 ?_)) 3 (by decide)
  intro i hi
  have := mem_range.mp (r hi)
  exact witnessLate i (List.mem_range.mpr this) (by have := e i hi;omega)

theorem packed (h : Blocks S) :
    ∃ i j, 1 ≤ i ∧ i≤2 ∧ 3≤j ∧ j≤30 ∧ ({0,i,j,31} : Finset ℕ) ⊆ S := by
  obtain ⟨a,b,⟨i,u,l,r⟩,⟨j,v,f,g⟩⟩ := h
  exact ⟨i,j,l,r,f,g,by simp [insert_subset_iff,a,b,u,v]⟩

lemma fourCount (l : 1 ≤ i) (r : i≤2) (a : 3≤j) (b : j≤30) :
    ({0,i,j,31} : Finset ℕ).card=4 := by
  rw [card_insert_of_notMem (by simp;omega),card_insert_of_notMem (by simp;omega),
    card_insert_of_notMem (by simp;omega),card_singleton]

theorem lower (h : Sufficient S) (r : S ⊆ range 32) :
    0 ∈ S ∧ 31 ∈ S ∧ 4≤S.card := by
  have b := must h r
  obtain ⟨i,j,l,u,v,w,d⟩ := packed b
  exact ⟨b.1,b.2.1,(fourCount l u v w).symm.le.trans (card_le_card d)⟩

theorem recognizesFour (l : 1 ≤ i) (r : i≤2) (a : 3≤j) (b : j≤3) :
    Sufficient {0,i,j,31} := by
  intro c t h
  have m (k) (p : k ∈ ({0,i,j,31} : Finset ℕ)) : Flow41.square (t+2*k) c=sequence k := by
    rw [←sample_ok];exact h _ p
  refine Sparse.choose (i:=i) l r (m 0 (by simp)) ?_ ?_ (m 31 (by simp))
  · rw [m i (by simp),sequence,decide_eq_true (by omega)]
  have v := m j (by simp)
  rw [show j=3 by omega] at v
  exact v

theorem optimal (r : S ⊆ range 32) (few : S.card≤4) :
    Sufficient S ↔ ∃ i j, 1 ≤ i ∧ i≤2 ∧ 3≤j ∧ j≤3 ∧ S={0,i,j,31} := by
  constructor
  · intro h
    obtain ⟨i,j,l,u,v,w,d⟩ := packed (must h r)
    have eq := eq_of_subset_of_card_le d (few.trans (fourCount l u v w).symm.le)
    refine ⟨i,j,l,u,v,?_,eq.symm⟩
    by_contra! hi
    obtain ⟨f,g,a,n,b⟩ := Sparse.late j (List.mem_range.mpr (by omega)) hi
    apply n
    apply (Sparse.agreeOn.mp (h _ _ ?_)) 3 (by decide)
    rw [←eq]
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact f
    · exact b _ (List.mem_range.mpr (by omega))
    · exact a
    exact g
  rintro ⟨i,j,l,u,v,w,rfl⟩
  exact recognizesFour l u v w

end Sparse
end New18.Room.Flow62
#print axioms New18.Room.Flow62.Sparse.must
#print axioms New18.Room.Flow62.Sparse.lower
#print axioms New18.Room.Flow62.Sparse.recognizesFour
#print axioms New18.Room.Flow62.Sparse.optimal
