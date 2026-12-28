import FlowFlat56
import FlowBranch56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

variable {w : ℕ}
structure Grid (x L w t k : ℕ) : Prop where
  panel : Panel x L t
  prior : ∀ r∈insert k (rows x L t), ∀ i, t ≤ i → i < t+L → Cell r i
  forks : ∀ r∈insert k (rows x L t), ∀ s∈insert k (rows x L t), r<s →
    ∀ i, t ≤ i → i < t+L → Fork i r s
  synchrony : ∀ r∈insert k (rows x L t), ∀ s∈insert k (rows x L t),
    ∀ i, t ≤ i → i < t+w →
    later r t+later s i=later r i+later s t ∧
    later s t+length r t=later s i+length r i

theorem grids (c : Scale x L m n) (y : w≤L) (b : Broken k) (l : 3*x≤k)
    (v : t∈clear x L w) : Grid x L w t k := by
  have a := panels c (b.1.mono l) (mem_sdiff.mp v).1
  have e := a.place
  have := c.space
  have := c.alive
  have z : ∀ r∈insert k (rows x L t), ∀ i, t ≤ i → i < t+L → Cell r i := by
    intro r u i h f
    rcases mem_insert.mp u with rfl|q
    · exact failed b (by omega) (by omega)
    exact a.all _ q _ h f
  refine ⟨a,z,fun r h s u g i d j => compare_rows (z _ h i d j) (z _ u i d j) g,?_⟩
  intro r h s u i g d
  exact multiline (z r h t le_rfl (by omega)) (z r h i g (by omega))
    (z s u t le_rfl (by omega)) (z s u i g (by omega)) (steady c v y g d).symm

def stamp (k t r : ℕ) := later k t + length r t

theorem before_alarm (b : Broken k) (d : 2≤t) (h : t≤k) :
    stamp k t k < later k 1 := by
  have v := failed b (by omega : 0 < t) h
  have a := (top t).max 5 (by decide) (by omega) rfl
  rw [stamp,v.extend]
  exact (Decode49.next_start v.at_tip.slot).trans_le (row_earlier (by omega : 2*1+2≤tip t-1))

theorem Grid.record (v : Grid x L w t k) (l : 3*x≤k) (a : r∈rows x L t)
    (d : 2≤x) (b : Broken k) :
    stamp r t r < later k t ∧ stamp k t r < later k 1 ∧
    visit (stamp r t r)=(.F,false) ∧ visit (stamp k t r)=(.F,true) ∧
    pos (stamp k t r)=k+2*r+7 ∧
    ∀ i, t ≤ i → i < t+w → stamp r i r=stamp r t r ∧ stamp k i r=stamp k t r := by
  have z := v.panel.range r a
  have := v.panel.place
  have m : r∈insert k (rows x L t) := mem_insert_of_mem a
  have g := mem_insert_self k (rows x L t)
  have p := v.forks r m k g (by omega) t le_rfl (by omega)
  have s := p.rise
  have f := before_alarm b (show 2≤t by omega) (by omega)
  refine ⟨p.disjoint,?_,p.old,p.new,p.right,?_⟩
  · unfold stamp at *;omega
  intro i h u
  exact ⟨(v.synchrony r m r m i h u).2.symm,(v.synchrony r m k g i h u).2.symm⟩

theorem Grid.spacing (v : Grid x L w t k) (l : 3*x≤k) (a : r∈rows x L t)
    (b : s∈rows x L t) (u : r<s) :
    stamp k t s=stamp k t r+2*(s-r) ∧ stamp k t s<stamp k t r+4*L ∧
    stamp k t s + 2*(k-s) = stamp k t k ∧
    stamp r t r < later s t := by
  have z := v.panel.range r a
  have e := v.panel.range s b
  have := v.forks s (mem_insert_of_mem b) k (mem_insert_self _ _) (by omega)
    t le_rfl (by omega)
  have f := compare_rows (v.panel.all r a t le_rfl (by omega))
    (v.panel.all s b t le_rfl (by omega)) u
  have := this.rise
  have := f.rise
  refine ⟨?_,?_,?_,f.disjoint⟩ <;> unfold stamp <;> omega

end New18.Room.Flow56
#print axioms New18.Room.Flow56.grids
#print axioms New18.Room.Flow56.before_alarm
#print axioms New18.Room.Flow56.Grid.record
#print axioms New18.Room.Flow56.Grid.spacing
