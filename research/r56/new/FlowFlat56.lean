import FlowRows56
import FlowLadder56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

open Flow48
variable {w : ℕ}

noncomputable def interrupted (x w : ℕ) :=
  (doneSet (6*x) ×ˢ range w).image fun e => (e.1-3)/2-e.2

noncomputable def clear (x L w : ℕ) := sites x L \ interrupted x w

theorem abundant (c : Scale x L m n) (p : 1≤w) (q : 128*w≤m) :
    x≤4*(clear x L w).card := by
  have h := c.space
  have y := c.alive
  have a := counting (6*x) (n:=m) (by have := c.outer;omega)
  have d : (interrupted x w).card ≤ (doneSet (6*x)).card*w := by
    simpa only [interrupted,card_product,card_range] using (card_image_le
      (s:=doneSet (6*x) ×ˢ range w) (f:=fun e => (e.1-3)/2-e.2))
  have z : 4*(interrupted x w).card≤x := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<w by omega)
    have e : m*(doneSet (6*x)).card≤27*x := by omega
    nlinarith only [d,e,Nat.mul_le_mul_right (doneSet (6*x)).card q,Nat.zero_le x]
  have f : sites x L ⊆ clear x L w ∪ interrupted x w := by
    intro r u
    by_cases e : r∈interrupted x w
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨u,e⟩)
  have := (card_le_card f).trans (card_union_le _ _)
  have := numerous c
  omega

theorem steady (c : Scale x L m n) (h : t∈clear x L w) (y : w≤L)
    (a : t ≤ i) (b : i<t+w) : tip i=tip t := by
  obtain ⟨p,q⟩ := mem_sdiff.mp h
  have z := mem_Ico.mp (mem_filter.mp p).1
  have := c.space
  have := c.alive
  induction i,a using Nat.le_induction with
  | base => rfl
  | succ i a ih =>
    rw [tip];split
    · rename_i v
      have f : 2*i+3∈doneSet (6*x) := mem_done.mpr ⟨⟨by omega,v⟩,by omega⟩
      exact (q (mem_image.mpr ⟨(2*i+3,i-t),mem_product.mpr ⟨f,mem_range.mpr (by omega)⟩,
        by dsimp only;omega⟩)).elim
    exact ih (by omega)

/-- In the same plateau, later starts catch up exactly at one F0.
All earlier comparisons to a different row also split at one instant. -/
theorem coincide (v : Cell r i) (z : Cell r j) (e : tip i=tip j) :
    later r i+length r i=later r j+length r j := by
  rw [v.extend,z.extend,e]

theorem reset (v : Cell r i) (z : Cell r j) (u : r≤s) (e : tip i=tip j) :
    later r i+length s i=later r j+length s j := by
  have := coincide v z e
  have := v.low
  have := z.low
  unfold length at *
  omega

theorem multiline (v : Cell r i) (z : Cell r j) (a : Cell s i) (b : Cell s j)
    (e : tip i=tip j) :
    later r i+later s j=later r j+later s i ∧
    later s i+length r i=later s j+length r j := by
  have := coincide v z e
  have := coincide a b e
  have := v.low
  have := a.low
  have := b.low
  have := z.low
  unfold length at *
  omega

end New18.Room.Flow56
#print axioms New18.Room.Flow56.abundant
#print axioms New18.Room.Flow56.steady
#print axioms New18.Room.Flow56.coincide
#print axioms New18.Room.Flow56.reset
#print axioms New18.Room.Flow56.multiline
