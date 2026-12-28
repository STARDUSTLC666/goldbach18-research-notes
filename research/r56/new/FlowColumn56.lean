import FlowScale55
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

/-- Cell (r,i) exists when the trajectory reaches this O test in row r.
This definition does not assume a failed row. -/
structure Cell (r i : ℕ) : Prop where
  positive : 0 < i
  low : i ≤ r
  prior : Good r
  high : Flow44.maximal r (2*i+2)

theorem Cell.real (v : Cell r i) :
    Reached (later r i) (pair (2*i+2) (Flow54.tail r i)) r :=
  Decode49.anchor v.prior v.high (by omega) (by unfold Flow54.tail;omega)
    (by have := v.low;unfold Flow54.tail;omega)

theorem Cell.opening (v : Cell r i) :
    Opening (later r i) (2*i+2) ∧ pos (later r i)=r :=
  ⟨Flow54.opening v.real.config (by omega),v.real.head⟩

theorem failed (h : Broken k) (a : 0 < i) (c : i≤k) : Cell k i := by
  refine ⟨a,c,h.1,?_⟩
  intro p q y z l f g
  exact (missed h l y z ⟨f,g⟩).elim

theorem diagonal (g : Good i) (l : 0 < i) : Cell i i :=
  ⟨l,le_rfl,g,fun _ _ _ _ _ _ _ => by omega⟩

theorem ordered (a : 0 < i) (b : i<j) (c : j≤r) :
    later r j + drag j < later r i := by
  have y := row_next (show 2*j+2+Flow54.tail r j=2*r+4 by unfold Flow54.tail;omega)
    (by omega) (by unfold Flow54.tail;omega)
  have z : Contact36.cut (2*j+2)≠0 := even_blocked _ (by omega)
  rw [Flow40.ticks,ite_eq_right z] at y
  have w := row_earlier (k:=r) (show 2*i+2≤2*j+2-1 by omega)
  unfold later drag lag
  omega

theorem Cell.stops (v : Cell r i) : later r i+drag i < Flow54.start (r+1) := by
  have m := v.low
  have a := (Flow44.arrived v.prior v.high (by omega) (q:=Flow54.tail r i)
    (by unfold Flow54.tail;omega) (by unfold Flow54.tail;omega)).time
  have z : Contact36.cut (2*i+2)≠0 := even_blocked _ v.positive
  rw [Flow40.advance (by omega),Flow40.ticks,ite_eq_right z] at a
  unfold later drag lag Flow54.start
  omega

theorem Cell.follows (v : Cell r i) (a : r<s) :
    later r i+drag i < later s j := by
  have d := v.stops
  have e := Flow44.time_le (show r+1≤s from a)
  unfold Flow54.start at d
  unfold later atRow at *
  omega

theorem Cell.prefix (v : Cell r i) (h : i<r) :
    ∃ n, Flow54.start i+n=fork i i ∧ later r i+n=fork r i ∧
      Replay r i (later r i) n ∧ 4*(i+1)^3<3*n := by
  have g : Good (i+1) := v.prior.mono h
  obtain ⟨n,y⟩ := first g
  have e := (locate v.positive g y).1
  have a := translated h.le
  exact ⟨n,e,by omega,replay g.prev h y v.real,(y.length g.prev v.positive).2⟩

end New18.Room.Flow56
#print axioms New18.Room.Flow56.Cell.real
#print axioms New18.Room.Flow56.Cell.opening
#print axioms New18.Room.Flow56.failed
#print axioms New18.Room.Flow56.diagonal
#print axioms New18.Room.Flow56.ordered
#print axioms New18.Room.Flow56.Cell.stops
#print axioms New18.Room.Flow56.Cell.follows
#print axioms New18.Room.Flow56.Cell.prefix
