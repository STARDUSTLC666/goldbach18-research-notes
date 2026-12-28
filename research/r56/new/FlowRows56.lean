import FlowRare56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

def band (x : ℕ) := Ico x (2*x)
def near (t L : ℕ) := Ico (t+L) (t+3*L)
noncomputable def rows (x L t : ℕ) := near t L \ thin x L
noncomputable def sites (x L : ℕ) :=
  (band x).filter fun t => L≤(rows x L t).card

lemma weight (U V : Finset ℕ) (L : ℕ) :
    (∑ t∈U,(V.filter fun r => r∈near t L).card) ≤ V.card*(2*L) := by
  have d (r : ℕ) (_h : r∈V) :
      (U.filter fun t => r∈near t L).card ≤ 2*L := by
    have w : (U.filter fun t => r∈near t L) ⊆ Ico (r+1-3*L) (r+1-L) := by
      intro t y
      have e := mem_Ico.mp (mem_filter.mp y).2
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have := card_le_card w
    rw [Nat.card_Ico] at this
    omega
  have e : (∑ t∈U,∑ r∈V, if r∈near t L then (1:ℕ) else 0) =
      (∑ r∈V,∑ t∈U, if r∈near t L then (1:ℕ) else 0) := sum_comm
  simp only [sum_boole,Nat.cast_id] at e
  rw [e]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum d

theorem numerous (c : Scale x L m n) : x≤2*(sites x L).card := by
  have v : sites x L⊆band x := filter_subset _ _
  let U := band x \ sites x L
  have d (t : ℕ) (h : t∈U) : L≤((thin x L).filter fun r => r∈near t L).card := by
    obtain ⟨e,a⟩ := mem_sdiff.mp h
    have u : (rows x L t).card < L := lt_of_not_ge fun l => a (mem_filter.mpr ⟨e,l⟩)
    have y : near t L ⊆ rows x L t ∪ ((thin x L).filter fun r => r∈near t L) := by
      intro r q
      by_cases g : r∈thin x L
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨g,q⟩))
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨q,g⟩))
    have := (card_le_card y).trans (card_union_le _ _)
    rw [near,Nat.card_Ico] at this
    unfold near;omega
  have y := (sum_le_sum d).trans (weight U (thin x L) L)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,←Nat.mul_assoc] at y
  have z := Nat.le_of_mul_le_mul_right y (show 0<L from c.alive)
  have w : U.card+(sites x L).card=x := by
    rw [show U=band x \ sites x L from rfl,card_sdiff_add_card_eq_card v,band,Nat.card_Ico]
    omega
  have := rare c
  omega

structure Panel (x L t : ℕ) : Prop where
  place : x≤t ∧ t<2*x
  many : L≤(rows x L t).card
  range : ∀ r∈rows x L t, t+L≤r ∧ r<t+3*L ∧ r<3*x
  all : ∀ r∈rows x L t, ∀ i, t ≤ i → i < t+L → Cell r i

theorem panels (c : Scale x L m n) (g : Good (3*x)) (h : t∈sites x L) : Panel x L t := by
  obtain ⟨a,y⟩ := mem_filter.mp h
  have z := mem_Ico.mp a
  have := c.space
  have := c.alive
  have b (r : ℕ) (e : r∈rows x L t) : t+L≤r ∧ r<t+3*L ∧ r<3*x := by
    have := mem_Ico.mp (mem_sdiff.mp e).1
    omega
  refine ⟨z,y,b,?_⟩
  intro r e i l w
  obtain ⟨s,u,j⟩ := b r e
  exact deep j (g.mono j) (mem_sdiff.mp e).2 i (by omega) (by omega) (by omega)

end New18.Room.Flow56
#print axioms New18.Room.Flow56.weight
#print axioms New18.Room.Flow56.numerous
#print axioms New18.Room.Flow56.panels
