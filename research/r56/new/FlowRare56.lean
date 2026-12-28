import FlowColumn56
import Capacity48
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

open Flow48

lemma sparse (A : Finset ℕ) (v : A ⊆ doneSet x) (l : ∀ a∈A,2^m≤a) :
    m*A.card≤5*x/2+16 := by
  have low : (2^m)^A.card ≤ ∏ a∈A,a := by
    rw [←prod_const]
    exact prod_le_prod l
  have h : (∏ a∈A,a) ∣ mass x :=
    together fun a h => ⟨(mem_done.mp (v h)).1,dvd_prod_of_mem (fun i => i) (v h)⟩
  rw [←pow_mul] at low
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (low.trans ((Nat.le_of_dvd (mass_pos x) h).trans (mass_general x)))

lemma counting (x : ℕ) (y : 2^(2*n)≤x) :
    n*(doneSet x).card≤x+5*x/2+16 := by
  let A := (doneSet x).filter (fun a => 2^n≤a)
  have l := sparse A (filter_subset _ _) (m:=n) (fun _ h => (mem_filter.mp h).2)
  have z : doneSet x ⊆ range (2^n) ∪ A := by
    intro a v
    rw [mem_union,mem_range]
    exact (lt_or_ge a (2^n)).imp id (fun w => mem_filter.mpr ⟨v,w⟩)
  have d := (card_le_card z).trans (card_union_le _ _)
  rw [card_range] at d
  have w := Nat.mul_le_mul_left n d
  rw [Nat.mul_add] at w
  have r := Nat.mul_le_mul_right (2^n) (Nat.lt_two_pow_self (n:=n)).le
  rw [Nat.mul_comm 2 n,pow_mul,pow_two] at y
  omega

structure Scale (x L m n : ℕ) : Prop where
  alive : 1≤L
  space : 3*L≤x
  outer : 2^(2*m)≤x
  inner : 2^(2*n)≤L
  pay : 8192*L≤m*n

/-- All possible short successful rows, with overcount.
Membership is a condition on potential slot labels, independent of arrival. -/
noncomputable def thin (x L : ℕ) :=
  ((doneSet (6*x) ×ˢ doneSet (8*L))).image fun e => (e.1+e.2-4)/2

theorem rare (c : Scale x L m n) : 4*(thin x L).card≤x := by
  have a := counting (6*x) (n:=m) (by have := c.outer;omega)
  have b := counting (8*L) (n:=n) (by have := c.inner;omega)
  have l := c.alive
  have h := c.space
  have y := c.pay
  have e : m*(doneSet (6*x)).card≤27*x := by omega
  have f : n*(doneSet (8*L)).card≤44*L := by omega
  have p : (thin x L).card ≤ (doneSet (6*x)).card*(doneSet (8*L)).card := by
    rw [←card_product]
    exact card_image_le
  apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
  nlinarith only [Nat.mul_le_mul e f,Nat.mul_le_mul y p,Nat.zero_le (x*L)]

theorem deep (u : r<3*x) (g : Good (r+1)) (v : r∉thin x L) :
    ∀ i, 0 < i → i≤r → r < i+3*L → Cell r i := by
  intro i a e y
  obtain ⟨p,q,z⟩ := Flow44.merged g (by omega)
  have m := z.sum
  have t : 3*L≤q := by
    by_contra! d
    apply v
    have w : Flow44.size p∈doneSet (6*x) := mem_done.mpr
      ⟨⟨by unfold Flow44.size;omega,z.clears.1⟩,by unfold Flow44.size;omega⟩
    have j : Flow44.size q∈doneSet (8*L) := mem_done.mpr
      ⟨⟨by unfold Flow44.size;omega,z.clears.2⟩,by unfold Flow44.size;omega⟩
    exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨w,j⟩,by simp only;omega⟩
  refine ⟨a,e,g.prev,?_⟩
  intro w j l h f s t'
  have := z.highest _ _ l h f s t'
  unfold Flow44.size at *
  omega

end New18.Room.Flow56
#print axioms New18.Room.Flow56.sparse
#print axioms New18.Room.Flow56.counting
#print axioms New18.Room.Flow56.rare
#print axioms New18.Room.Flow56.deep
